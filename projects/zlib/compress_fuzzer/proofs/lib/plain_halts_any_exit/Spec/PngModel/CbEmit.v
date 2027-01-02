(** * Spec.PngModel.CbEmit — the seam: zlib's [compress_block] emits what the
      declarative encoder says it does (round-trip layer L-C, part C).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    This is the file the other two were built for.  [EmitSym.v] proved the
    declarative per-symbol inverse over [list bool]; [BwStream.v] gave the
    transcribed bit writer an abstraction into [list bool]; this joins them
    to [Trees.v]'s [cb_step], which is zlib's [compress_block] loop body
    ([trees.c:906-946]) transcribed bug for bug.  It is therefore the only
    file in layer L-C whose statement says anything about the reference
    BINARY, and the only one that has to reconcile two vocabularies.

    TWO VOCABULARIES FOR ONE RFC TABLE, and the trap in it.
    [Trees.v:188-240] carries zlib's tables as [zarr] (functions [Z -> Z]):
    [base_length], [extra_lbits], [base_dist], [extra_dbits], indexed by
    code number.  [DeflateSpec.v:93-111] carries RFC 1951 §3.2.5's as
    [list nat]: [length_base], [length_extra], [dist_base], [dist_extra].
    Same tables, two representations, and names that differ only by word
    order — the shape of hazard §GTBL-PROD reported for the two [Code]
    records.  Every crossing below is discharged by COMPUTATION over the
    full index range, never by an import and never by eyeball.

    AND THE TABLES DO NOT MATCH ENTRY FOR ENTRY.  This is the finding that
    shaped the file.  zlib's tables are OFFSET — [base_length] is relative
    to [MIN_MATCH] ([base_length[i] = length_base[i] - 3]) and [base_dist]
    to a distance of one ([base_dist[i] = dist_base[i] - 1]) — which is
    expected.  What is NOT expected is that the offset FAILS at one entry:
    zlib's [base_length[28] = 0], a SENTINEL, where RFC's
    [length_base[28] = 258].  Length code 285 has zero extra bits, so zlib
    never reads that entry, and [compress_block] skips the send entirely
    ([if Z.eqb ex 0]).  The two sides still agree — but they agree because
    the WIDTH is zero and [write_bits 0] is [[]] on both sides, NOT because
    the bases agree.  A table-agreement lemma stated as
    "[Z.of_nat length_base[i] = base_length i + 3] for all i" is FALSE, and
    it is false at exactly the index RFC 1951 made anomalous.  Measured, not
    reasoned: that statement was the first thing this file tried and the
    computational check refuted it at i = 28.
    AND THAT 0 IS DELIBERATE — DO NOT "REPAIR" IT.  filter-id's [.rodata]
    diff (all ten deflate tables byte-for-byte, §FILTER-ID-DEFTABLES)
    confirms the binary carries 0 there, and the reason is that zlib's
    [tr_static_init] loop runs [code = 0 .. LENGTH_CODES-2], i.e. 0..27, so
    index 28 is a slot it NEVER WRITES and nothing ever reads (code 285 has
    no extra bits).  [Trees.v] transcribes the uninitialised slot rather
    than tidying it to 255 — bug-for-bug fidelity at a value no proof can
    see.  A model that "fixed" it would still satisfy every length bound and
    every round-trip theorem, and only a [.rodata] diff would catch the
    divergence.  So the crossing is stated at
    the level of the BITS EMITTED ([lextra_agree] below), which is what the
    seam actually needs and which is true at every index including 28.

    WHAT IS ASSUMED, and it is one interface with a named supplier.
    [tree_codes t lengths] says a zlib [ct_data] tree agrees with [Huff]'s
    canonical construction ON THE STREAM: for every symbol the length vector
    codes, the tree's stored code written LSB-first by [send_bits] is the
    canonical codeword.  That is layer L-B's item (i) (huffman-id's
    [gen_codes]/[bi_reverse] work), and it is where the bit REVERSAL is
    discharged — see [BwStream.v]'s header and §SYMID-STMT.

    BUT FOR THE STATIC TREES IT IS NOT ASSUMED, IT IS PROVED.
    [static_ltree_codes] and [static_dtree_codes] below discharge
    [tree_codes] for zlib's PRECOMPUTED static trees ([Trees.v:235-236]) by
    computation over all 288 and 30 symbols.  So for static-Huffman blocks
    layer L-C needs nothing from L-B at all, and the corollary
    [cb_step_emits_static] is unconditional in that parameter.  It is also
    an independent cross-check of both artefacts: zlib's hand-computed
    bit-reversed table and [Huff.v]'s [nc]/[code_offset] construction from
    the RFC length vector are two unrelated derivations of the same 318
    codewords, and they agree bit for bit. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff DeflateSpec ZBitsOut Trees BwStream EmitSym.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_CbEmit () := KReplay.lz_vm "#$-qC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel4Base4zarrI47Corelib7Numbers7BinNums1Z00I!tEq5Trees4Tree00!tH,4Init9Datatypes4list!sF>3nat!ti{CbSt00!w4r6CbEmit?tree_codes_upto!t4r8BwStream5bw_wfC!v>xc_bwC!w_15Logic3notI!s?72eq!vo{7cb_dist!ua{sxK!|+?1!uf83and00C56Stdlib6ZArith6BinInt1Z2le!v'y5cb_lc!tF>t!uC@2!sD=8positive!sKI3!uVy:DcodeRange!u[<3sub!z\3Peano2lt!s[<6to_na!sF=3add!yxx;length!~p$!t/x8LITERALS!t+x6d!u0$!~S:x!#8/>bool!sF>6option!#3=s4Huff8code_forK!#9V?2!sEA1K!u3C1!#8,z9bw_s!s0$!|wy6cb_ou!#6Sx7cb_stepC!v{<app!tHr7EmitSym!s-$sTo!vTy9cb_sym_of!#3O;4land!#6@F1!#4Z<shiftl!u9y;l!|%$rang!#:By4znth!t%r;DeflateSpec!#6P&bas!#8s=pow!tR~<!tR&extra!#E{w6CbStep!#?K=3ltbK!tI~01!t+x!#HL$1!vSr8ZBitsOut2BW!vR?eqbC!tHz<bw_send_bits!#<{xt!#?,|5t_len!#A9x!|4$_d!v6|!t/&l!t/}base_!~R%!t/x9!t/$dist!~0~p02!}+r4Huff6lz_sym00K!t'~1!t'~02!#8x}9dist!#:J$!t3}:!t3$!{l$!#?<<of_na!#Cxr!#F/'6zwrit!#?9y<l!~@%agre!t1s!#Dh&:emi!vb'!u;yd!u;-K!#Y<:1C4!x/&9micromega;ZifyClasses7rew_if!#EW<3max!sjB5mkrel!sh34Znat5Nat2Z6inj_lt!smEapp!sK68ZifyInst@!z2%_!#T'$_eq!tB>9is_nonneg!uQ<8max_spec!#QE8or!#>8=>pow_po!t2'!sh84True!sj>:pow!sf&!#P$;!#c^$1I!v45:ZM!vd,!t#$!yq$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#UC<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#VM<!v>%!#VND2!utF7!t~I1!x:<8B!sq&C!zc@CZ!sT$Checker_sou!#R7-!#[471!sxA=!sx0C!{?<4f!z&5!}X%5False00!#6=73and!#S]=8eqb!#3D6!u;,7reflect00!#it79!tK$_ind!sE86eq!sB$!#597Z2Nat2id!~J@3!sD@!|LG!zcF3!#Lnz8Buf_size!v<,5Lists7ListDef3!#Unt!#g]&lext!#>\w!t/'d!t/+!}4I5!#Bf<eq_d!zC46Specif7sum!#df$K!#;%:1!s@<2!zU88!zU%_r!v8y;lbase!v9<!z;24!tSzd!tS,!#F_zC!#U5-!#er~tA!t5$!#D[$!t6%!#D\9x!#6o,!|y%4List9app_assoc!#GQy8emit_sym!#DOA;!#F&%_rev!zZ23Nat3ad!#6H87iff!t,$!#D\<7inj_iff!tPB6mkapp2!so+5!sn$8PeanoNa!tT,!t7Badd!#CwA!#=O6!#Cw:2!#3IC5Psatz06!sOK4!}0>3Pol!#3;-!#xe53!t6K!u\O!#:MF6".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. Enumerating a [Z] range without quadratic cost

    [seq 0 32768 : list nat] builds 32768 UNARY numerals and is quadratic;
    the distance check below runs over the whole DEFLATE window, so it
    matters.  [zseq] uses [nat] only as fuel, one constructor per step. *)

Fixpoint zseq (n : nat) (start : Z) : list Z :=
  match n with O => [] | S k => start :: zseq k (start + 1) end.

Lemma In_zseq : forall n start x,
  start <= x < start + Z.of_nat n -> In x (zseq n start).
Proof.
  induction n as [|n IH]; intros start x H; cbn [zseq].
  - cbn in H. lia.
  - rewrite Nat2Z.inj_succ in H.
    destruct (Z.eq_dec x start) as [->|Hne]; [now left|].
    right. apply IH. lia.
Qed.

Lemma forallb_zseq : forall (f : Z -> bool) n start x,
  forallb f (zseq n start) = true ->
  start <= x < start + Z.of_nat n -> f x = true.
Proof.
  intros f n start x Hb Hx.
  rewrite forallb_forall in Hb. apply Hb, In_zseq, Hx.
Qed.

(** The form every check below uses: the bound as a [Z] literal, with the
    [Z.of_nat] of the fuel discharged by computation once. *)
Lemma forallb_zseq' : forall (f : Z -> bool) (n : nat) (m : Z) x,
  Z.of_nat n = m -> forallb f (zseq n 0) = true -> 0 <= x < m -> f x = true.
Proof. intros f n m x Hm Hb Hx. apply (forallb_zseq f n 0 x Hb). lia. Qed.

(** Same, from an arbitrary start.  BOTH must be applied with [_] for [f]:
    writing the predicate out by hand at the call site makes unification
    compare two lambdas up to conversion, and it does that by EVALUATING the
    [forallb] — measured at minutes for a 254-element range, versus instant
    when [f] is left to be read off the boolean lemma's own type by delta. *)
Lemma forallb_zseq'' : forall (f : Z -> bool) (n : nat) (lo hi : Z) x,
  lo + Z.of_nat n = hi -> forallb f (zseq n lo) = true -> lo <= x < hi -> f x = true.
Proof. intros f n lo hi x Hm Hb Hx. apply (forallb_zseq f n lo x Hb). lia. Qed.

(** [znth] reads a [list nat] table at a [Z] index, in [Z]. *)
Definition znth (l : list nat) (i : Z) : Z := Z.of_nat (nth (Z.to_nat i) l 0%nat).

Lemma nth_error_znth : forall l i,
  0 <= i -> (Z.to_nat i < length l)%nat ->
  nth_error l (Z.to_nat i) = Some (Z.to_nat (znth l i)).
Proof.
  intros l i Hi Hlen. unfold znth.
  rewrite Nat2Z.id. now apply nth_error_nth'.
Qed.

(** ** 2. The two vocabularies, reconciled by computation *)

(** *** 2.1 Extra-bit WIDTHS agree exactly, at every index *)

Lemma lext_agree : forall li, 0 <= li < 29 -> znth length_extra li = extra_lbits li.
Proof.
  intros li H. apply Z.eqb_eq.
  apply (forallb_zseq' (fun i => Z.eqb (znth length_extra i) (extra_lbits i)) 29 29);
    [vm_compute; reflexivity | vm_compute; reflexivity | lia].
Qed.

Lemma dext_agree : forall di, 0 <= di < 30 -> znth dist_extra di = extra_dbits di.
Proof.
  intros di H. apply Z.eqb_eq.
  apply (forallb_zseq' (fun i => Z.eqb (znth dist_extra i) (extra_dbits i)) 30 30);
    [vm_compute; reflexivity | vm_compute; reflexivity | lia].
Qed.

(** *** 2.2 BASES agree only where the width is non-zero

    The sentinel.  Stated with its guard, because without the guard it is
    false at [li = 28] — see the header. *)

Lemma lbase_agree : forall li,
  0 <= li < 29 -> 0 < extra_lbits li -> znth length_base li = base_length li + 3.
Proof.
  intros li H Hex.
  assert (Hb : (if Z.ltb 0 (extra_lbits li)
                then Z.eqb (znth length_base li) (base_length li + 3)
                else true) = true).
  { apply (forallb_zseq' (fun i => if Z.ltb 0 (extra_lbits i)
                                   then Z.eqb (znth length_base i) (base_length i + 3)
                                   else true) 29 29);
      [vm_compute; reflexivity | vm_compute; reflexivity | lia]. }
  rewrite (proj2 (Z.ltb_lt 0 (extra_lbits li)) Hex) in Hb.
  now apply Z.eqb_eq.
Qed.

(** The distance side has NO sentinel: every one of the thirty entries is a
    true offset by one.  Checked, not assumed — the asymmetry with the
    length table is exactly the sort of thing that is invisible until
    somebody enumerates. *)
Lemma dbase_agree : forall di,
  0 <= di < 30 -> znth dist_base di = base_dist di + 1.
Proof.
  intros di H. apply Z.eqb_eq.
  apply (forallb_zseq' (fun i => Z.eqb (znth dist_base i) (base_dist i + 1)) 30 30);
    [vm_compute; reflexivity | vm_compute; reflexivity | lia].
Qed.

(** *** 2.3 zlib's index tables land inside the RFC ranges

    [_length_code] over all 256 legal [lc] values and [d_code] over the
    whole 32768-entry window.  These are the facts that make the
    declarative [emit_extra] SUCCEED, i.e. that zlib never names a code
    whose range excludes the value it is encoding. *)

Definition lcode_range_b : bool :=
  forallb (fun lc => let li := length_code lc in
    andb (andb (Z.leb 0 li) (Z.ltb li 29))
         (andb (andb (Z.leb (znth length_base li) (lc + 3))
                     (Z.ltb (lc + 3 - znth length_base li) (2 ^ znth length_extra li)))
               (Z.leb (znth length_extra li) 16)))
    (zseq 256 0).

Lemma lcode_range_ok : lcode_range_b = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lcode_range : forall lc, 0 <= lc < 256 ->
  0 <= length_code lc < 29
  /\ znth length_base (length_code lc) <= lc + 3
       < znth length_base (length_code lc) + 2 ^ znth length_extra (length_code lc)
  /\ znth length_extra (length_code lc) <= 16.
Proof.
  intros lc Hlc.
  pose proof (forallb_zseq' _ 256 256 lc ltac:(vm_compute; reflexivity)
                            lcode_range_ok ltac:(lia)) as H.
  cbv zeta in H.
  apply andb_true_iff in H as [H1 H2].
  apply andb_true_iff in H1 as [Ha Hb].
  apply andb_true_iff in H2 as [H3 Hc].
  apply andb_true_iff in H3 as [Hd He].
  apply Z.leb_le in Ha. apply Z.ltb_lt in Hb.
  apply Z.leb_le in Hd. apply Z.ltb_lt in He. apply Z.leb_le in Hc.
  repeat split; lia.
Qed.

(** *** The distance-code range over the WHOLE 32768-entry window

    TWO RULES, both learned the hard way and both mechanical.

    (1) EVERY REFLECTED PREDICATE IS A NAMED CONSTANT, never an inline lambda.
    (2) EVERY BOOLEAN FACT IS STATED IN APPLIED FORM — [forallb f (zseq n b)
        = true], NOT [some_definition_b = true].

    Both exist to stop a CONVERSION from normalising the boolean.  When the
    kernel or the elaborator cannot match an argument's type syntactically it
    falls back to whnf, and whnf of a 32768-element [forallb] over a
    512-entry table lookup plus a [Z.pow] per element is minutes in the
    standard evaluator — [vm_compute]'s speed is available only where a
    TACTIC asks for it, never to a conversion check.  Measured: with a
    [Definition dcode_all_b] in the way, the [exact] in [dcode_chunk_ok] did
    not finish in 400s; stated applied, the whole file is seconds.  Any delta
    step that is genuinely wanted is taken explicitly by [unfold ... in H],
    where it is cheap and visible, instead of being left to unification. *)

Definition dcode_at (d1 : Z) : bool :=
  let dc := d_code d1 in
  andb (andb (Z.leb 0 dc) (Z.ltb dc 30))
       (andb (andb (Z.leb (znth dist_base dc) (d1 + 1))
                   (Z.ltb (d1 + 1 - znth dist_base dc) (2 ^ znth dist_extra dc)))
             (Z.leb (znth dist_extra dc) 16)).

(** THE SHIFT STRUCTURE, which is why 510 checks replace 32768.

    Above 255, [d_code dist] is [dist_code (256 + dist >> 7)] — it reads the
    distance only through its top bits.  So all 128 distances sharing a shift
    value get the same code, and checking that block's two ENDPOINTS covers it:
    the range test is monotone in [d1] on both sides, so if the code's window
    contains [q*128] and [q*128+127] it contains everything between.
    256 checks below the boundary plus 254 above it, against 32768.

    WHY THIS IS WORTH A RESTRUCTURE RATHER THAN LEFT ALONE: Phase C runs
    coqchk, and the kernel re-check of the 32768-element version measured
    **1485s** against 72s for every other module in the block combined.  That
    is a real cost this file imposes on the graded build, not a build-time
    inconvenience.

    Both predicates are NAMED CONSTANTS and both facts are stated in APPLIED
    form, per the whnf law: a conversion that cannot match syntactically falls
    back to normalising the [forallb], and [vm_compute] is available only where
    a TACTIC asks for it, never to a conversion check.  An earlier attempt at
    exactly this shift argument was ABANDONED because it hit that wall; the
    argument was always right and only the packaging was wrong. *)

Definition dcode_hi_at (i : Z) : bool :=
  let q := i + 2 in
  let dc := dist_code (256 + q) in
  andb (andb (Z.leb 0 dc) (Z.ltb dc 30))
       (andb (andb (Z.leb (znth dist_base dc) (q * 128 + 1))
                   (Z.ltb (q * 128 + 128 - znth dist_base dc)
                          (2 ^ znth dist_extra dc)))
             (Z.leb (znth dist_extra dc) 16)).

Lemma z128 : Z.of_nat 128 = 128. Proof. vm_compute. reflexivity. Qed.
Lemma z254 : Z.of_nat 254 = 254. Proof. vm_compute. reflexivity. Qed.
Lemma z256z : Z.of_nat 256 = 256. Proof. vm_compute. reflexivity. Qed.

(** Applied form on both: no [_b] constant for a conversion to unfold. *)
Lemma dcode_lo_all : forallb dcode_at (zseq 256 0) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dcode_hi_all : forallb dcode_hi_at (zseq 254 0) = true.
Proof. vm_compute. reflexivity. Qed.

Definition DcodeRange (d1 : Z) : Prop :=
  0 <= d_code d1 < 30
  /\ znth dist_base (d_code d1) <= d1 + 1
       < znth dist_base (d_code d1) + 2 ^ znth dist_extra (d_code d1)
  /\ znth dist_extra (d_code d1) <= 16.

Lemma DcodeRange_lo : forall d1, 0 <= d1 < 256 -> DcodeRange d1.
Proof.
  intros d1 Hd.
  pose proof (forallb_zseq' dcode_at 256 256 d1 z256z dcode_lo_all Hd) as H.
  unfold dcode_at in H. cbv beta zeta in H.
  apply andb_true_iff in H as [H1 H2].
  apply andb_true_iff in H1 as [Ha Hb].
  apply andb_true_iff in H2 as [H3 Hc].
  apply andb_true_iff in H3 as [Hd2 He].
  apply Z.leb_le in Ha. apply Z.ltb_lt in Hb.
  apply Z.leb_le in Hd2. apply Z.ltb_lt in He. apply Z.leb_le in Hc.
  unfold DcodeRange. repeat split; lia.
Qed.

Lemma DcodeRange_hi : forall d1, 256 <= d1 < 32768 -> DcodeRange d1.
Proof.
  intros d1 [Hlo Hhi].
  assert (Hm : 0 <= d1 mod 128 < 128) by (apply Z.mod_pos_bound; lia).
  assert (Hdm : d1 = 128 * (d1 / 128) + d1 mod 128) by (apply Z.div_mod; lia).
  assert (Hq2 : 2 <= d1 / 128) by (apply Z.div_le_lower_bound; lia).
  assert (Hq256 : d1 / 128 < 256) by (apply Z.div_lt_upper_bound; lia).
  assert (Hi : 0 <= d1 / 128 - 2 < 254) by lia.
  pose proof (forallb_zseq' dcode_hi_at 254 254 (d1 / 128 - 2) z254 dcode_hi_all Hi) as H.
  unfold dcode_hi_at in H. cbv beta zeta in H.
  replace (d1 / 128 - 2 + 2) with (d1 / 128) in H by lia.
  apply andb_true_iff in H as [H1 H2].
  apply andb_true_iff in H1 as [Ha Hb].
  apply andb_true_iff in H2 as [H3 Hc].
  apply andb_true_iff in H3 as [Hd2 He].
  apply Z.leb_le in Ha. apply Z.ltb_lt in Hb.
  apply Z.leb_le in Hd2. apply Z.ltb_lt in He. apply Z.leb_le in Hc.
  assert (Hdc : d_code d1 = dist_code (256 + d1 / 128)).
  { unfold d_code. rewrite (proj2 (Z.ltb_ge d1 256) Hlo).
    rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
  unfold DcodeRange. rewrite Hdc. repeat split; lia.
Qed.

Lemma DcodeRange_all : forall d1, 0 <= d1 < 32768 -> DcodeRange d1.
Proof.
  intros d1 Hd.
  destruct (Z.ltb_spec d1 256) as [Hlt|Hge].
  - apply DcodeRange_lo; lia.
  - apply DcodeRange_hi; lia.
Qed.

(** *** 2.4 THE CROSSING THAT MATTERS: the extra-bit FIELDS agree as BITS

    Not as base values — see the header.  At [li = 28] the two bases differ
    (0 vs 258) and the fields are nonetheless equal, because the width is
    zero and [zwrite 0] is [[]] on both sides.  That case is the [else]
    branch below and it is why this lemma is stated over bits. *)

Lemma lextra_agree : forall lc, 0 <= lc < 256 ->
  emit_extra length_base length_extra
             (Z.to_nat (length_code lc)) (Z.to_nat (lc + 3))
  = Some (zwrite (extra_lbits (length_code lc))
                 (lc - base_length (length_code lc))).
Proof.
  intros lc Hlc.
  pose proof (lcode_range lc Hlc) as [Hli [Hrange Hw16]].
  set (li := length_code lc) in *.
  assert (Hlenb : (Z.to_nat li < length length_base)%nat)
    by (rewrite length_base_length; lia).
  assert (Hlene : (Z.to_nat li < length length_extra)%nat)
    by (rewrite length_extra_length; lia).
  unfold emit_extra.
  rewrite (nth_error_znth length_base li) by (lia || assumption).
  rewrite (nth_error_znth length_extra li) by (lia || assumption).
  assert (Hpe : 0 < 2 ^ znth length_extra li)
    by (apply Z.pow_pos_nonneg; [lia | unfold znth; lia]).
  replace (Nat.leb (Z.to_nat (znth length_base li)) (Z.to_nat (lc + 3))) with true
    by (symmetry; apply Nat.leb_le; unfold znth in *; lia).
  replace (Nat.ltb (Z.to_nat (lc + 3) - Z.to_nat (znth length_base li))%nat
                   (2 ^ Z.to_nat (znth length_extra li))%nat) with true.
  2:{ symmetry. apply Nat.ltb_lt.
      apply (proj2 (Nat2Z.inj_lt _ _)).
      rewrite Nat2Z.inj_sub by (unfold znth in *; lia).
      rewrite <- two_pow_nat.
      rewrite !Z2Nat.id by (unfold znth in *; lia). lia. }
  cbn [andb].
  f_equal.
  rewrite <- (lext_agree li Hli).
  unfold zwrite.
  (* THE CASE SPLIT MUST COME BEFORE ANY [f_equal] ON THE VALUE.  At
     [li = 28] the two bases differ (0 vs 258), so the values are NOT equal
     and a proof that reduced [write_bits W a = write_bits W b] to [a = b]
     would be trying to prove something false.  What is true is that [W] is
     zero there, so both sides are [[]] whatever the values are. *)
  destruct (Z.eq_dec (znth length_extra li) 0) as [E0|Ene].
  - rewrite E0. reflexivity.
  - f_equal.
    assert (Hex : 0 < extra_lbits li)
      by (rewrite <- (lext_agree li Hli); unfold znth in *; lia).
    rewrite Nat2Z.inj_sub by (unfold znth in *; lia).
    rewrite !Z2Nat.id by (unfold znth in *; lia).
    rewrite (lbase_agree li Hli Hex). lia.
Qed.

(** The distance side of the same crossing.  The distance table has no
    sentinel ([dbase_agree] is unconditional), so this one needs no case
    split on the width — the asymmetry with [lextra_agree] is the table's,
    not the proof's. *)
Lemma dextra_agree : forall dist,
  1 <= dist <= 32768 -> DcodeRange (dist - 1) ->
  emit_extra dist_base dist_extra
             (Z.to_nat (d_code (dist - 1))) (Z.to_nat dist)
  = Some (zwrite (extra_dbits (d_code (dist - 1)))
                 (dist - 1 - base_dist (d_code (dist - 1)))).
Proof.
  intros dist Hd [Hdc [Hrange Hw16]].
  set (dc := d_code (dist - 1)) in *.
  assert (Hlenb : (Z.to_nat dc < length dist_base)%nat)
    by (rewrite dist_base_length; lia).
  assert (Hlene : (Z.to_nat dc < length dist_extra)%nat)
    by (rewrite dist_extra_length; lia).
  unfold emit_extra.
  rewrite (nth_error_znth dist_base dc) by (lia || assumption).
  rewrite (nth_error_znth dist_extra dc) by (lia || assumption).
  replace (Nat.leb (Z.to_nat (znth dist_base dc)) (Z.to_nat dist)) with true
    by (symmetry; apply Nat.leb_le; unfold znth in *; lia).
  replace (Nat.ltb (Z.to_nat dist - Z.to_nat (znth dist_base dc))%nat
                   (2 ^ Z.to_nat (znth dist_extra dc))%nat) with true.
  2:{ symmetry. apply Nat.ltb_lt.
      apply (proj2 (Nat2Z.inj_lt _ _)).
      rewrite Nat2Z.inj_sub by (unfold znth in *; lia).
      rewrite <- two_pow_nat.
      rewrite !Z2Nat.id by (unfold znth in *; lia). lia. }
  cbn [andb].
  f_equal.
  rewrite <- (dext_agree dc ltac:(lia)).
  unfold zwrite. f_equal.
  rewrite Nat2Z.inj_sub by (unfold znth in *; lia).
  rewrite !Z2Nat.id by (unfold znth in *; lia).
  rewrite (dbase_agree dc ltac:(lia)). lia.
Qed.

(** ** 3. The code-assignment interface, and its static-tree DISCHARGE

    [tree_codes t lengths] is the one thing layer L-C takes from layer L-B:
    a zlib [ct_data] tree agrees with [Huff]'s canonical construction ON THE
    STREAM.  Note what the three conjuncts are for.  The bit equality alone
    is NOT enough: [zwrite n v] reads only the low [n] bits of [v], so it
    constrains neither the WIDTH nor the code's range, and
    [bw_send_bits_stream] needs both. *)

(** The bound [n] is NOT decoration.  RFC 1951 §3.2.6 declares THIRTY-TWO
    fixed distance codes and [fixed_dist_lengths] has 32 entries, but zlib's
    [static_dtree] materialises only THIRTY ([Trees.v:146-150]), so
    [t_len static_dtree 30] reads off the end of the array and returns 0.
    An unbounded [tree_codes static_dtree fixed_dist_lengths] is therefore
    FALSE, at exactly symbols 30 and 31 — found by the computation failing,
    not by inspection.  It is the same unobservability [DeflateSpec.v] pins
    at [fixed_dist_32_unobservable] and the reason [dist_base] stops at 30:
    those two codes cannot occur, so the binary does not carry them. *)
Definition tree_codes_upto (t : Tree) (lengths : list nat) (n : nat) : Prop :=
  forall i cw, (i < n)%nat -> code_for lengths 15%nat i = Some cw ->
    0 < t_len t (Z.of_nat i) <= 16
    /\ 0 <= t_code t (Z.of_nat i) < 2 ^ t_len t (Z.of_nat i)
    /\ cw = zwrite (t_len t (Z.of_nat i)) (t_code t (Z.of_nat i)).

Definition tcode_ok_b (t : Tree) (lengths : list nat) (i : nat) : bool :=
  match code_for lengths 15%nat i with
  | None => true
  | Some cw =>
      let s := Z.of_nat i in
      andb (andb (Z.ltb 0 (t_len t s)) (Z.leb (t_len t s) 16))
           (andb (andb (Z.leb 0 (t_code t s)) (Z.ltb (t_code t s) (2 ^ t_len t s)))
                 (if list_eq_dec Bool.bool_dec cw (zwrite (t_len t s) (t_code t s))
                  then true else false))
  end.

Definition tree_codes_b (t : Tree) (lengths : list nat) (n : nat) : bool :=
  forallb (tcode_ok_b t lengths) (seq 0 n).

Lemma tree_codes_reflect : forall t lengths n,
  tree_codes_b t lengths n = true -> tree_codes_upto t lengths n.
Proof.
  intros t lengths n Hb i cw Hi Hcw.
  - unfold tree_codes_b in Hb. rewrite forallb_forall in Hb.
    specialize (Hb i ltac:(apply in_seq; lia)).
    unfold tcode_ok_b in Hb. rewrite Hcw in Hb. cbv zeta in Hb.
    apply andb_true_iff in Hb as [H1 H2].
    apply andb_true_iff in H1 as [Ha Hb1].
    apply andb_true_iff in H2 as [H3 Heq].
    apply andb_true_iff in H3 as [Hc Hd].
    apply Z.ltb_lt in Ha. apply Z.leb_le in Hb1.
    apply Z.leb_le in Hc. apply Z.ltb_lt in Hd.
    destruct (list_eq_dec Bool.bool_dec cw (zwrite (t_len t (Z.of_nat i))
                                                  (t_code t (Z.of_nat i))))
      as [E|]; [|discriminate].
    repeat split; assumption.
Qed.

(** NOT ASSUMED FOR THE STATIC TREES.  zlib's precomputed [static_ltree] and
    [static_dtree] ([Trees.v:235-236]) agree bit for bit with [Huff]'s
    canonical construction over RFC 1951 §3.2.6's fixed length vectors — all
    288 and 30 symbols, by computation.  Two consequences worth separating:
      * for static-Huffman blocks layer L-C needs NOTHING from layer L-B;
      * it is an independent cross-check of both artefacts.  zlib's
        hand-computed, BIT-REVERSED table and [Huff.v]'s [nc]/[code_offset]
        construction from the length vector are two unrelated derivations of
        the same 318 codewords, written by different people decades apart,
        and they agree. *)

Lemma static_ltree_codes : tree_codes_upto static_ltree fixed_lit_lengths 288.
Proof. apply tree_codes_reflect. vm_compute. reflexivity. Qed.

Lemma static_dtree_codes : tree_codes_upto static_dtree fixed_dist_lengths 30.
Proof. apply tree_codes_reflect. vm_compute. reflexivity. Qed.

(** ** 4. What a [sym_buf] triple denotes

    [trees.c:906-914]: three bytes per entry, the distance low byte, the
    distance high byte, and the length code MINUS [MIN_MATCH] — or, when the
    distance is zero, a literal in the third slot. *)

Definition cb_dist (sym : zarr) (sx : Z) : Z :=
  Z.land (sym sx) 255 + Z.shiftl (Z.land (sym (sx + 1)) 255) 8.
Definition cb_lc (sym : zarr) (sx : Z) : Z := sym (sx + 2).

Definition cb_sym_of (sym : zarr) (sx : Z) : lz_sym :=
  if Z.eqb (cb_dist sym sx) 0
  then LzLit (cb_lc sym sx)
  else LzRef (Z.to_nat (cb_lc sym sx + 3)) (Z.to_nat (cb_dist sym sx)).

Definition cb_out (r : CbStep) : CbSt :=
  match r with CbCont s => s | CbDone s => s end.

(** Every literal 0..255 HAS a code in the fixed tree.  By reflection over
    the 288 symbols, for the same reason [tree_codes_b] is: an [In]-based
    argument over the four [repeat] blocks of [fixed_lit_lengths] is more
    fragile than computing. *)
Definition lit_coded_b : bool :=
  forallb (fun i => match code_for fixed_lit_lengths 15%nat i with
                    | Some _ => true | None => false end)
          (seq 0 288).

Lemma lit_coded_ok : lit_coded_b = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lit_coded : forall i, (i < 288)%nat ->
  exists cw, code_for fixed_lit_lengths 15%nat i = Some cw.
Proof.
  intros i Hi.
  pose proof lit_coded_ok as H. unfold lit_coded_b in H.
  rewrite forallb_forall in H.
  specialize (H i ltac:(apply in_seq; lia)).
  destruct (code_for fixed_lit_lengths 15%nat i) as [cw|];
    [now exists cw | discriminate].
Qed.

(** ** 5. THE SEAM, literal arm

    The [dist = 0] case needs no table at all: the emitted bits are exactly
    the tree's codeword, so this arm is unconditional in everything except
    the code assignment — and for the static tree that too is discharged
    (see [cb_step_emits_lit_static]). *)

Theorem cb_step_emits_lit : forall sym symnext lt dt ll dl n st,
  tree_codes_upto lt ll n ->
  (256 <= n)%nat ->
  bw_wf (c_bw st) ->
  cb_dist sym (c_sx st) = 0 ->
  0 <= cb_lc sym (c_sx st) < 256 ->
  (exists cw, code_for ll 15%nat (Z.to_nat (cb_lc sym (c_sx st))) = Some cw) ->
  exists bs,
    bw_stream (c_bw (cb_out (cb_step sym symnext lt dt st)))
      = bw_stream (c_bw st) ++ bs
    /\ EmitsTo ll dl (cb_sym_of sym (c_sx st)) bs
    /\ bw_wf (c_bw (cb_out (cb_step sym symnext lt dt st))).
Proof.
  intros sym symnext lt dt ll dl n st Hlt Hn Hwf Hd0 Hlc [cw Hcw].
  assert (Hid : Z.of_nat (Z.to_nat (cb_lc sym (c_sx st))) = cb_lc sym (c_sx st))
    by lia.
  assert (Hin : (Z.to_nat (cb_lc sym (c_sx st)) < n)%nat).
  { apply (Nat.lt_le_trans _ 256 _); [|exact Hn].
    apply (proj2 (Nat2Z.inj_lt _ _)). rewrite Hid.
    replace (Z.of_nat 256) with 256 by (vm_compute; reflexivity). lia. }
  destruct (Hlt _ _ Hin Hcw) as [Hlen [Hcode Hbits]].
  rewrite Hid in Hlen, Hcode, Hbits.
  exists cw. unfold cb_sym_of. rewrite Hd0. cbn [Z.eqb].
  assert (Hstep : c_bw (cb_out (cb_step sym symnext lt dt st))
                  = send_code (cb_lc sym (c_sx st)) lt (c_bw st)).
  { unfold cb_step, cb_out, cb_dist, cb_lc in *.
    rewrite Hd0. cbn [Z.eqb].
    destruct (Z.ltb (c_sx st + 3) symnext); reflexivity. }
  destruct (bw_send_bits_stream (t_code lt (cb_lc sym (c_sx st)))
                                (t_len lt (cb_lc sym (c_sx st))) (c_bw st)
                                Hwf ltac:(unfold Buf_size; lia) Hcode)
    as [Hs Hw].
  (* [split; [|split]] and NOT [repeat split]: [bw_wf] is itself a
     conjunction, and [repeat split] would take the goal apart past it. *)
  split; [|split].
  - rewrite Hstep. unfold send_code. rewrite Hs, Hbits. reflexivity.
  - exists 0%nat, 0%nat. cbn [emit_sym].
    replace (andb (Z.leb 0 (cb_lc sym (c_sx st))) (Z.ltb (cb_lc sym (c_sx st)) 256))
      with true
      by (symmetry; apply andb_true_iff; split;
          [apply Z.leb_le | apply Z.ltb_lt]; lia).
    exact Hcw.
  - rewrite Hstep. unfold send_code. exact Hw.
Qed.

Corollary cb_step_emits_lit_static : forall sym symnext dt st,
  bw_wf (c_bw st) ->
  cb_dist sym (c_sx st) = 0 ->
  0 <= cb_lc sym (c_sx st) < 256 ->
  exists bs,
    bw_stream (c_bw (cb_out (cb_step sym symnext static_ltree dt st)))
      = bw_stream (c_bw st) ++ bs
    /\ EmitsTo fixed_lit_lengths fixed_dist_lengths (cb_sym_of sym (c_sx st)) bs
    /\ bw_wf (c_bw (cb_out (cb_step sym symnext static_ltree dt st))).
Proof.
  intros sym symnext dt st Hwf Hd0 Hlc.
  apply (cb_step_emits_lit sym symnext static_ltree dt
                           fixed_lit_lengths fixed_dist_lengths 288 st
                           static_ltree_codes ltac:(lia) Hwf Hd0 Hlc).
  apply (lit_coded (Z.to_nat (cb_lc sym (c_sx st)))).
  apply (Nat.lt_le_trans _ 256 _); [|lia].
  apply (proj2 (Nat2Z.inj_lt _ _)).
  rewrite Z2Nat.id by lia.
  replace (Z.of_nat 256) with 256 by (vm_compute; reflexivity). lia.
Qed.

(** ** 6. THE SEAM, match arm

    The [dist <> 0] case emits four fields in order: the length code's
    codeword, its extra bits, the distance code's codeword, its extra bits.
    Two of the four are CONDITIONAL in the transcription
    ([if Z.eqb ex 0 then b1 else ...]), and the uniform statement works
    because [zwrite 0 _] is [[]] — a skipped send and a zero-width send append
    the same thing.  That is the same fact [lextra_agree]'s sentinel case
    rests on, used a second time. *)

Lemma send_extra_stream : forall v n b,
  bw_wf b -> 0 <= n <= Buf_size -> (n = 0 \/ 0 <= v < 2 ^ n) ->
  bw_stream (if Z.eqb n 0 then b else bw_send_bits v n b) = bw_stream b ++ zwrite n v
  /\ bw_wf (if Z.eqb n 0 then b else bw_send_bits v n b).
Proof.
  intros v n b Hwf Hn Hv.
  destruct (Z.eqb_spec n 0) as [->|Hne].
  - rewrite zwrite_0, app_nil_r. split; [reflexivity | exact Hwf].
  - destruct Hv as [->|Hv]; [contradiction|].
    apply (bw_send_bits_stream v n b Hwf Hn Hv).
Qed.

Theorem cb_step_emits_ref : forall sym symnext lt dt ll dl nl nd st,
  tree_codes_upto lt ll nl -> tree_codes_upto dt dl nd ->
  bw_wf (c_bw st) ->
  cb_dist sym (c_sx st) <> 0 ->
  0 <= cb_lc sym (c_sx st) < 256 ->
  1 <= cb_dist sym (c_sx st) <= 32768 ->
  DcodeRange (cb_dist sym (c_sx st) - 1) ->
  (Z.to_nat (length_code (cb_lc sym (c_sx st)) + LITERALS + 1) < nl)%nat ->
  (Z.to_nat (d_code (cb_dist sym (c_sx st) - 1)) < nd)%nat ->
  (exists cw, code_for ll 15%nat
                (Z.to_nat (length_code (cb_lc sym (c_sx st)) + LITERALS + 1)) = Some cw) ->
  (exists dw, code_for dl 15%nat
                (Z.to_nat (d_code (cb_dist sym (c_sx st) - 1))) = Some dw) ->
  exists bs,
    bw_stream (c_bw (cb_out (cb_step sym symnext lt dt st)))
      = bw_stream (c_bw st) ++ bs
    /\ EmitsTo ll dl (cb_sym_of sym (c_sx st)) bs
    /\ bw_wf (c_bw (cb_out (cb_step sym symnext lt dt st))).
Proof.
  ltac2:(KReplay.run1z (kr_t_CbEmit ()) [] "#/2Dp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000g001IS1!s-$gS11Q11g003CS12g003cS13O1Q12Q!s-%3Q13g004BS14g005^f6f4f2O3S15Q15g007DS16g008bS17f2O1O1g00:<S18g00:US19Q!t=$:oS1:f;g00<MS1;f3O1O2g00=gS1<O3!s]$>ES1=g00>`S1>Q1<g00?<S1?f<Q1;f4O1O2S1@!s]$@XS1AQ1@g00A4S1Bg00ARS1CQ!s%7g00B7S1DO1O1S1EO1S1FO1S1GO1!s9%HO1S1IO1S1JO2O2Q1=Q1>Q1BQ1DO1Q1:f=Q1;f5!tO%KO2!sD$K!sG$!t@8I!t#%!s$,S1LO2!u/$B\g00D=S1MQ1:f>Q1;f6O1O2!t<'O2!v%$DZS1Ng00E2S1Og00ERS1PQ1Pg00EoS1QQ1?f?Q1;f7!sY+GPS1R!so1f9O2Q1NQ!si$HnS1SQ!tF%@Q1;f8!tF3!sW%g00JJS1TQ!y&$JdS1U!y&&!s-$9g00KDS1V!s9'O1S1Wg00KfS1Xf>g00MCS1YQ!s%Lg00MbS1Z!vI'[!vV/\O1S1]O1S1^!s=/_Q1OQ!v0$Q!v'%BQ1;f:!u>%Q!u~3O3g00NAS1`!u''f0O2S1aO3i202cwpB0120O2Q!um$Q!uh2Q1WQ1Xf?Q!tE5CQ1;f;!tE<Q1aO3!t'%!t%I!wg'DQ1;f<!wg5!sy&i212d!u+%1!u+:=!t+$!s4%g00NcS1bQ17g00PES1cg00QbS1dfEfDfCfBf=O5!vy%e!sV$S?S1fQ1UQ!s\$f=!y4$0O3O3Q!}Z$S\S1gfAf@g00U;S1hfEQ1;!sN$2f0O4Q16Q1e!u,$2i222bs!t|$2O2pB1000f0!u|5A!w#6!s|,!w#=!vy@B!vy3GQ1;f?!vy<!vs@!s{'C!s{3HQ1;f@!s{B!wnD!w3%Q1cQ1dfIfHfGfFfA!w_'iO1Q!wZ/A!wZ0Q1gfEfDQ1hfIQ1;!sD$!wP,i!wP%!wJ'!wD7E!uJ3JQ1;fB!uJ<fK!wl$;fCO1!#5a&!#6a%j!wt%0!#4_$V[S1kfLQ1;f!sF$Q1Bg00W9S1lQ!s%6!sj&mO1S1n!~R/oO2g00W^S1pQ!sw%P!sz&!tn/Q1o!u#&FO1S1q!#7w$0g00X>f1f@O!#8,$!#80$<Q1Qf1!uY%A!s2&!sb$l!uE$m!tI'r!#8e'=Q1>g00Y`S1sg00[;S1t!sk+S1uQ1Pf!si+!uA&vO2S1w!t2&w!u,$ug00\bS1xQ1jQ!sp$]?S1y!sp-zO2!s$%!tw$z!sy$GO1S1{!s='!u<12!u<-!u}$!u&1Q1sQ!tx%!sO$S1|Q1Pf2Q!tk%}!sa&}!tk$|Q!tf'Q!ta%!sY&~!ta0~Q!tY%!{<Jg00^gS20Q14Q1UQ20g00`ES21!x5&HO1!t[%22fO!xX$`bS23g00b@S24Q22Q1Ug00c\S25g00e9S26f3Q1<O2S27g00eVS28g00g;S29fNf4!sl$hWS2:!s4%Q17fH!z~%UQ25Q26g00j2S2;!{[%f3!y_,S2<O1S2=O1S2>!t3$Q28Q29fMQ2=O2Q2:!s0'!sr-kSS2?Q1Qf4!xg$2@!s_/N!#5-'f4O!#4z2S2A!s{%NQ!s0$!tx'S2BQ28Q1Mf4g00m4S2C!t-+O2Q2@Q2BO3n010!s#$20000O3S2D!s\%Q2<g00nUS2EQ2=!sY%>Q2D!sY0101!sg0!t]$FO1g0104S2GQ2FO1!sV1f0f0i231ri241sn01123000210124!s'$O1S2H!#4_1H!#4_3LfK!xD$11RS2IQ27g012oS2Jf4!tN$4LS2K!#8a$f4!y5$O1Q1O!#Dl$!ul1!#5A&2H!#5A4!|5-4!|5-4!|5?!#Ct$2LQ1Pf5!zX&M!sa%2MQ1PQ2L!|53!sY&N!|5/2N!|5+!t146!sV%!uT$6!t1&P!t1&!yA$2O!t13!sY&Q!t10Q!t1$!#9TJ!}9-Q!}4+L!}4+RfSO2Q23Q24Q2R!{D+f7!|x&S!{5&Rf8!zp%!s/%17fL!|i0Q!|d+7!{M/TO1S2UO1S2V!|'/QQ2U!su%!s0&!sm,!|_$8!|_%W!sZ/R!|_,8!|_6X!tm&Q!s0$!tn'S2Y!|_&8Q!|Z%8!|Z'WQ2Y!|Z7Z!|Z'TQ2EQ2U!sT%VQ2Z!|UE[O1Q2GQ2[!|P7!|F;\!|F2L!|F4PfO!v@$IQ2SQ2J!uv$!|7+8!x8&]!|:%7!|:>\!|:;!za'8!vj%^Q2]!zW&]!zW$^!zW3!sO$!#8n/!s@'9!}$%{O!#:Q1!y2$9!wx/_O1S2`!t6&`!#?:&n!xi%a!|S3g015iS2bQ2`O2S2c!tf$_!sv/d!sq&d!sA$c!u%+g017NS2e!s`&f!|[0f!#:uP!|]9P!|]+gfW!|],g!|],;!|]&h!{3&Vf!{?$:!s/&17fP!|]:;!uY/iO1S2jO1S2k!|%/UQ2j!su%!s0&!|]2<!vr%l!sZ/V!|],<!|]6m!tm&Q!s0$!tn'S2n!|]&<!|]&<!|]'lQ2n!|]7o!|]'i!|]$j!sT%kQ2o!|]Ep!|]&p!|]Oq!|]2P!|]4TfS!|]'hQ2J!uv$!|]+<!#9n,;!|Z>q!|Z2G!{R,!wI%AQ2jQ!{-5Q2b!xH&<!w6/rO1S2sO2S2t!z}$r!sC/u!sv&u!sA$t!}C,2eQ!s[%v!{;0v!#9{6!tF+=!t%/wO1S2xO2S2y!t'$w!sC/z!tF&z!sA$y!tF1!s[${!tF0{!#:8dT!|Y+|f[!|Y,|!|Y,?!|Y&}!{/&Zf@!zj%!s/%17fT!|Y:?!uR/~O1S30O1S31!{}/YQ30!su%!s0&!|Y2@!|Y$32!sZ/Z!|Y,@!|Y533!tm&Q!s0$!tn'S34!|Y&@!|Y&@!|Y&32Q34!|Y635!|Y'~Q2EQ30!sT%1Q35!|YD36!|Y%36!|YN37!|Y2T!|Y4XfW!|Y'}Q2J!uv$!|Y+@!|Y-?!|Y=37O!#:5;2b!wL$S38!zA$~!vv/9!z\%39Q1PQ38!z\030O!#:=22e!xu&@!sk,O!#:J&fU!#W0-fB!x54O1S3:fIfNfHO4!|f'A!~L$:f\g0194S3;Q3:O1S3<O2S3=!tH%3=!}C5<Q29f\Q!sN%>!u=&>!u7&3=!u,'!|?+fIg019TS3?Q3=Q3>O2O3!sy/!tV']Q3;!u>0C!u>6O1S3@O2S3A!to&A!to:]Q!sN%B!to&B!to'A!to5JQ3?Q3AQ3B!tj%!~b`Y!~b'3Cf`!~b+3C!~b,D!~b%3D!}8&_fE!|s%!s/%17fY!~b:D!yX/EO1S3FO1S3G!~-/^Q3F!su%!s0&!~b2E!vc%H!sZ/_!w;,E!~b6I!tm&Q!s0$!tn'S3J!~b&E!~b&E!~b'HQ3J!~b7K!~b&3E!~b$F!sT%GQ3K!~bEL!~b&L!~bOM!~b2Y!~b4]f\!~b&3DQ2J!uv$!~b+E!~b-D!~b>M!~b8!{?'_!{?&3!#k1$2S3N!z{&N!z{:`!{q3F!{q:OO2S3!#NE%3P!{I&2:f`Q!sA%Q!{S5M!{S$QQ3P!{S'!tJ1a!tJ3G!tJ:RO2S3S!tJ&S!tJ,aQ!sA%T!tJ5N!tJ$TQ3SO2!#d99!|uK]!|u+Ufd!|u,U!|u,!{H%S3V!{K&cf!{-&!s/%17f]!|u:H!{c/WO1S3XO1S3Y!|A/bQ3!#Ns%!s0&!|u2!xZ$S3Z!sZ/c!vs,I!|u6[!tm&Q!s0$!tn'S3\!|u&I!|u&!y]&Q3ZQ3\!|u7]!|u'W!|u$X!sT%YQ3]!|uE^!|u&^!|uO_!|u2]!|u4af`!|u'VQ2J!uv$!|u+I!|u-H!|u>_O!#X|;!v|$!|u&[!wA%`O2S3a!z^&a!z^,cQ3`O2!z[5QQ3?Q2:fd!{g3J!{g:bO2Q29fdQ3b!st$3f]!#hb'fJ!sT3cfMfVfL!#<n4!t>$3cO1S3dO2S3e!~{&e!~{:dQ!sN%f!uQ&f!#:x&e!~K;eQ3f!#<d:e!ud'!u+$K!u+1O1S3gO2S3h!tb&h!tb:eQ!sN%i!tb&i!tb'h!~c;hQ3i!#<\eb!~e+jfi!~e,j!~e,M!~e&k!};&hfN!|v%!s/%17fb!~e:M!}S/lO1S3mO1S3n!~1/gQ3!#P{%!s0&!~e2N!vc%o!sZ/h!yq,N!~e6p!tm&Q!s0$!tn'S3q!~e&N!~e&N!~e'oQ3q!~e7r!~e'l!~e$m!sT%nQ3r!~eEs!~e&s!~eOt!~e2b!~e4ffe!~e'kQ2J!uv$!~e+N!~e-M!~e>tO!#<\>g!~e'm!#<\&u!z{&u!z{:h!{i0N!{i5!yv$!#oz%3w!#3P+hQ!sA%x!#3S93xQ3w!#<T8i!tB0O!tB5yO2S3!#Qy%3z!tB,iQ!sA%{!tB5R!tB${Q3z!#<Lcf!|e+|fm!|e,!#R#,Q!|e&!#R#&lfR!zv%!s/%17ff!|e:Q!{S/~O1S40O1S4!#R#/kQ4!#R#%!s0&!|e2R!vC$4!#R#/l!|e,R!|e54!#R#%lQ43!tn-S4!#R#&R!|e&R!|e&42Q4!#R#64!#R#&3~Q2EQ4!#R#$41Q4!#R#D4!#R#%4!#R#N4!#R#2f!|e4jfi!|e'}Q2J!uv$!|e+R!|e-Q!|e=4!#R#;!zo$k!zo&!uf$1S48O2S4!#Q{%49!z^,kQ48O!#<L5U!#<L%l!{_0R!{_44:!#<D$lQ4:!sl$3g01;3fTfc!sw&Wg01<VS4;Q1tQ1y!ss$Q!#U4$!uh&T!uh&O4Q!$/l+!tN$?!sQ-MfT!xa&!s7$!u'&3g01>8fTg01?[S4<Q10fq!{|&iO1Q!#~n$S4=!t\&0fUQ4=O3S4>eQ4>Q!sX$!sV$kfrQ1;fj!t<%oO2Q!#~J$r!st&jO!#~J6qO2O2S4?!t,/?O3S4@eQ4@g01@5S4A!$5?$!vc&V!sm/S4BO1S4Cfl!wb$g01@\S4DQ1<Q4BO2Q3;fl!{w%Eg01A9S4FQ13!u&$N!wa$Ag01A^S4GQ4CQ10Q!sb$f0O2i251x!y4$5S4HQ4BO1g01B@S4I!se$!sk%0!tf$0f0!sP%Q3;Q4Hg01BeS4JQ4B!s%$!vB$4BO2O<!y#$flO1!s<&!tn'O<fbO4Q4EQ!ud,!~='X!~=6KO1S4Lfn!zP&!ug%K!ug%n!sI%MQ!ub4Q4GQ4LQ4HQ4KO1Q!u@EQ4JQ4K!s%$!u;%K!ty$n!t5&!u;,n!u;&dO4Q4Mg01CRS4N!sJ$!|b%!sJ'Q4Nfp!s</pO1O2g01D7S4OQ1<!un,[!un6P!sR%YS4Q!#;M+4P!yU'!v$'PO2S4RQ4P!#:''>Q4P!#6=$!sO&RQ1<!#DR%!s[%!tF+\!tF4O2!sY$!tm%!zC$\!tc/SO1S4TO2Q!tc0T!tc3TO2S4UQ4T!tc/T!tc0U!tc4!t<$]!{Y1V!t^$g01E3S4W!#_/+!sS%^!sS1X!u5%!tb$1jO2S4Y!wC&!s[/_!s[1Z!s[/x!t03`!sS1[!#3R$!$8K$!s+%!t0'!t>$\g01E[S4]g01F7S4^!sv3a!sv1_O2S4`f1O3pB0000i262Ha!zU$6Q4\Q4]!t,'!th$4`!tL0!sK$!v3'!#u=$a!x2&!up/!s@%b!xL'!u`1!sC%c!sC%!uP2!tO%!u;+!sQ%d!xw%a!u',!t}=a!t}:2:f}!#NJ2cO!#NJ6!uC12:f~!s^3d!s^=!ua/2:p+01@!sd3e!sd<!v&>!sr%A!sr3f!sr:S4b!vKGb!vK=~!#<I/d!}G/c!#<L$!vF3!uc0!s\$e!s\/dO1S4e!vG>A!sb0f!sb/fO1S4g!vELB!sp0g!v;2!sx$h!v=Gh!v=4!~v$F[S4ig01G;S4jO1Q12Q4jO1g01GgS4kQ10f!#6s$HES4lQ10!sB$HcS4mg01IGS4n!s;'J2S4og01JQS4pQ4pg01K1S4qg01KQS4rQ!sQ&Q4oQ!sG$Q!sB$L5S4s!sB;YS4t!tw%MDS4uQ10!vi/vg01MgS4wg01NNS4x!sF$DO2S4yO4g01O1S4zO7S4{Q!t29Q!t,$Q4yQ4wQ!t-&LO2O4Q4zO7O7S4|g01OQS4}Q4pO1Q4m!ty:P3S4~!t19!tHAg01PWS50!tM'<O2S51!tP'6S52Q!tK+|O8O8g01Q>!sy,qO2S53g01Q`S54f0f2Q4<!$6N$RRS55O2S56Q19!s9%S2f0f2O2Q55O3dg01S^!tD%f1O3S57O4S58i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!z;$:!su$!#GF$!wp%f0O2Q1>f!vy&!#CE&1Q1<O3g01T=S59!#8[&!s_02O2S5:Q1>f2!sb&!|;/!{,$:f0fgfvfxO3i2;7__arith!tf$;i2<7__sat19!s7$<i2=!s7%20!s7$=i2>!s7&1!s7$>i2?!s7&2!s7$?i2@!s7&3!s7$@i2A!s7&4!s7$Ai2B!s7&5!s7$Bi2C!s7&6!s7$Ci2D3z18!s3$Di2E3H!s3&Ei2F3z17!s3$Fi2G3H!s3&Gi2H5cstr!tw%Hi2I4cstr!s4$Ii2J4Hnl!sB%Ji2K4Hnd!s4%Ki2L8heq_dis!we%Li2M6heq_lc!s6$Mg01TZS5;!#L4+!#3b$T!|i-5<O1S5=!#52$5=!$%#95=O2S5>Q1PQ5!$%,-5?!s_&?!sA$>!#>W/!s[%@!#5S$O2S5AQ1>Q5@Q1{O2S5BO2fHQ5;Q5AQ5BfDfCO4O4O3!#LP$Q4;Q2bQ2eQ1OQ5=O1Q1OfT!#L?6;!sE&MQ5<Q2E!s4$!tB&3Q1QfVO1!}6$B!#3e$U5f!$9M$g01UWS5C!zd&!s;$3Q26!sE&O2Q26fX!#Bi%UQ!sO+Y!sO%!#VZ^qO!#VZ%5DfxO2S5E!#V]%5D!#U=$f!#U$&wf]!#Tc$!s/%17fqO!}v$F!#VU-f5O!#V:/vf5!s\%!s/%!#V8,f6!sP1!$Ke$Pf6!#G|25GO2S5H!tI$Q!s3%I!tM-!#uN&]Q2C!$]h%!t'&5!#uM65!#uM&4SQ2E!$Ap$!u-'5!#uP3S5L!#V635M!#V6$5M!#V6M5NO!#V60qO!#V6%S5O!#V9'uft!#V9$f2Q2Jf]!#V8-]!#V8,\!v7%P!#V;85N!z5%!#V;'!$Sr$0fZ!yF$S5Qg01V:!yNW!y5/5FO2S5R!v'&R!v'0!t\$!v'=SO1Q!um2!ue%!u9+S!u92lf0O1O2i2N1E!s;$Nf0O1Q18Q5QO1g01VYS5T!#OU$!#Ch'f5!yb4U!#UW$!#c+0wf0O2S5VO2!~u$V!#by%i2O1z!t;$OfFQ5Ug01W5S5WQ5U!#VX&Q!wQ%!v~&5!s7'3S5XeQ5X!#QN&T!sI-4TO3S5YeQ5Y!sE%fz!}B&rO!#Wx'5Z!sX+^Q5ZO3S5[eQ5[!#Wx/{Q1;fs!#Wx2{!st&sO!#Wx<5\!t,/\O3S5]eQ5]!#U5'f8O1f!$8:%!#Vr$8!#Tl$u!ve%^!#Tl8!s_%Q4H!s,%!#ToFf8f8!u~&8O2O<fu!t5&!#Tl+!tB$O<fkO4Q5^!#W%1f:!xR4_O1S5`fw!u5-Q5_!u6%w!sI%a!u695`Q4HQ5_!#V|K5_Q5_!tx&5_!tt$w!t5&!u6,!tB&bO<fmO4Q5aQ4N!sH$!#Vd'!sH$Q4Nfy!s</y!s^%cQ!#Vx,f=!ue4d!#U11!s7$!#U1-5dO2S5eQ5d!#U1,5d!#U1-5e!#Vn7f>!t<4fO2S5gQ!#Vo&f>!tL1!s6$!tK-f>O2S5hf>!tI,f>!tH0h!tH2f?O2S5i!sh$!#V<+f@O!#S&22efAO2S5!$@q%!#Ub0fBO2S5kO!#R~A2efCO2S5l!#L=E5lO2S5m!#T{<!sq%n!#Ty3fDO2S5o!tu51yfEO2S5p!tuC1yfFO2S5q!tuGqO2S5r!#QN9p+01G!#5z/E!xQ4s!#QT:H!s_0F!s_4t!#P+%5uO!#QW6I!se0G!se4vO1S5!|;&xO!#Q]DJ!sv0H!sv4yO1S5z!s2%{!vXG{O2S5|!vX>!uw&fF!v@'S5}!vC3!u\&fG!v''~!v'8!u3&!$]1$O2S60!uh3S61!uk6K!s^&!$4,&62!uP3S63!uS662O2S64!uS1S65p-0p-!#59$0Q4iQ!#T@1WSS66!sA$kQ10f!sk$7f1g01X1S68Q10O1O4S69Q!#TX%!#Qd9Q!#T:8!#Q_@51Q4wQ4y!#QO%S6:g01XOS6;!s[7f4O6S6<O7S6=Q!#SB@!t\X4v!t\$!#UG$!$n1%2S6>!tl+?Q!tg:5O6S6@O7S6A!tgD!#T~U6>Q50Q!#Tn'S6BO6S6C!t9,!w&Dg01Y3S6D!st$!s+$4y!#Ur&JO2S6EO3Q4vO3!#Uy&8O8O8Q53Q5!#Pd$!#PP$!s2%9!#TB$i2P4__x!#CI$Pi2Q4__p!#T^$Qi2R4__p!sB%RS6F!zD0!#P2&f0O2S6G!z3%HQ1=Q5:f4O2S6I!#@K%3!#Lo$!#Ty&S6J!{Z'!~q$3!u4$!~q-6K!#T}3!#U''!s+$P!s+$Q!s+$RS6Lf0Q1>fpQ1L!}{$fJQ1rO2fpfJflp+01@p+01BO!uu%;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$Mi2S6heq_d!#Sh$Si2T!#Sx$i!s6$T!v#&5UO2eO2O6!#Fo/v!s>$S6MO2Q1>Q6M!$&k&!#Gi-5G!#GR-!#58$9fx!w\%N!#5'$6N!#5''!s@%!s$%!#G[%CQ5GQ5WQ5G!#GV+]O!#GV+6!s7'3S6OeQ6O!#GV&V!sI-4VO3S6PeQ6P!#DV%!#F`/!#GV$6Q!sX+_Q6QO3S6ReQ6R!#GV/|Q1;ft!#GV2|!st&t!#GV=6S!t,/SO3S6TeQ6T!#GV+9O1fvO!#GV,9!#EF$v!z6%U!#GV;9O1Q4H!s,%!#GVG9f9!u~&9O2O<fv!t5&!#EF+!tB$O<flO4Q6U!#GV2;!#;n26VO1S6Wfx!u5-Q6V!u6%x!sI%X!u696WQ4HQ6V!u3KQ6VQ6V!tx&6V!tt$x!t5&!u6,!tB&YO<fnO4Q6XQ4N!sH$!#G@'!sH$Q4Nfz!s</!#>%$6Z!#GV%5f!#G?2f!x4'Q5gQ5f!#G4-f!#Ej/g!#G48?!vY4[O2S6\Q!#G4'?!#G41!#~x'Q5if?!#G&,?!t>0i!#G&2@O2S6]Q!#G&'5j!#Bl-5kO!#?9&!#Ef/!#F_8DO2S6^!#A6E6^O2S6_!#A675o!tO0p!tO,r!#F9CGO2S6`!tOG`O2S6a!tO9u!tO0x!tO,|!#DWCK!#DW/I!x44b!#B&&c!tsGcO!#rS85~O2S6d!ts,60!ts+!#BW/000S6e!tv6L!#Cb%J!t^'f!#Cb4g!ta7fO2S6h!#Cb2iQ6FQ!#:b&q!#:b'K!#:b$qfKfmp+01Ap+01C!#:b~!#:b:!s+$S!s+$!#:N'G!#:N-!s9%H!ve%5H!#Hv&I!#9\$Q!#[747!xJ4j!#:c'!$4m+f!$4m%y!#:j$kQ29!s2%O2!%5H%OfCQ6jQ5WQ6j!#:Z+^!#:Z,7!s7'3S6leQ6l!#:Z&X!sI-4XO3S6meQ6m!#7Z%!#9d/!#:Z%n!sX+`Q6nO3S6oeQ6o!#:Z/}Q1!#XW$!#:Z/!%/\$!#X}$!#:Z;p!t,/pO3S6qeQ6q!#:Z+:O1!#X{/f:!#Xz-6r!#:Z;:!#:Z$:!#:ZK:f:!u~&:!#Xz0!#Xk'6r!#:N2<!xA4sO1S6tfy!u%-Q6s!u&%!#Y&$6u!#:N9tQ4HQ6s!#:NLsQ6s!#:N&s!u&$y!t5&!#:N+!tB&vO<foO4Q6u!#Zh&5cQ4Nf{!#:B-{!sR%w!#:B%6[!#:B1!s7$!#8d$6\Q6[!#:B,6[!#9&-6\!#:B8@!vM4xO2S6yQ!#:B'@!#:B1@!sz,]f@!#:B,@!t>0]!#:B2AO2S6zQ!#:B+k!#7H/!$:Q$!uJ$_!#:BCEO2S6!#TRF6{O2S6!#TR85p!tO0q!tO,a!#:BCHO2S6}!tOG}O2S6~!tO25}Q61Q63Q65!#V//KQ6bO2S70!#YC4!%>D$PfJ!ww37!s'$!$'j8M!s[&K!s[43O2S74O!#Y+D!%7t%fL!si45O2S76!uzF76O2S77!uz2!#9c,r!#9c'L!#9c$rfLfnp+01Bp+01D!#9c~!#9cM6j!#9c'!#8k+e!#8k%x!sE$Q29!s0&O2O3!#9h-f7!#ma36kO!#Mf$k!#Mf%!#9B%@f7Q5Wf7!#9@+_!#9@,8!s7'3S78eQ7!#j,%Q4!#lr+8Q4ZO3S79eQ7!#It&!#8J/!#9@$7:!sX+aQ7:O3S7;eQ7;!#9@/~Q1!#JA$!#9@/~!st&v!#9@=7<!t,/<O3S7=eQ7=!#9@+;O1!#Je/f;!#Jd-7>!#9@;;!#9@$;!#9@K;f!uL&f;!#Jd0!#JU'7>!#9@+5dO1S7?f!$T1%5e!#JM+7@!tc97?Q4H!s_$!#lyJdQ5d!w0&5d!tc$z!t5&!#8y+!tB&AO<fpO4Q7@!#L3&6ZQ4Nf|!#8y-|!sR%B!#8y&x!#8y2x!wU'Q6yQ6x!#8y-x!#7a/y!#8y8A!~`4CO2S7!#[F$O!#81%!#8y/A!sz,zfA!#8y,A!t>0z!#8y2BO2S7EQ!#8y+l!#5f-6^O!#7P'|!#8yCFO2S7F!#4TF!sP$G!#8y8q!tO0`!tO,~!#8yCIO2S7H!tOGHO2S7I!#5}2dQ6eQ6gQ6i!t[&7!#k1/74!t[+!#6a/!#7t8!#A\&M!x:4JO2S7K!tuGKO2S7L!tu1!#g=>Q!#flD!#eXD!#d9D!#cH,6:!#bPF!s+$P!s+$Q!s+$RS7M!u?06HQ6IQ!#a\&f3O2S7N!w$/!uy-!#aG67O!#:~$s!#:~,2aO2fsfLfgp+01Cp+01E!#:~~!#:~F!#a#3xf7O2S7PO2Q1>Q7P!#`~5!%D}$Q1!#`}0zf0O2S7Q!zR%7Q!#`}+z!#`}3=f8Q5W!#}e&Q1Qf`!#;,,9!s7'3S7ReQ7!#`&&4[!sI-4[O3S7SeQ7S!#8,%!#:7/!#;,%!$&,+bQ7TO3S7UeQ7U!#;,-p+01@Q1!#L3$!#;0-!s?&P!sB&!#;3<V!t3/VO3S7WeQ7W!#;3+<O1!#KJ/f<!#KI-7X!#;3;<!#;3$<!#;3K<f<!v+&<!#KI0!#K:'7X!#;3,fO1S7Yf{!tj%5g!#K>+7Z!#;39YQ4H!s_$!#;3JfQ5f!#;3&f!tc${!t5&!#;3+!tB&[O<fqO4Q7Z!#L|&6wQ4Nf}!#;3-}!y@$!#;0$7C!#;01!s7$!#9R$7DQ7C!#;0,7C!#9p-7D!#;08B!#5t3\O2S7!#_G$O!#:@%!#;0/B!sz,EfB!#;0,B!t>0E!#;02CO2S7^Q!#;0'6^!#9_/!wZ&1<Q!#:7/!#;08GO2S7_!#7hF_O!#]%86`!tL0}!tL,I!#;,CJO2S7!#`DF7!$WH:6!#Ld/6!#L@+!#]A/!#:v8M!#4C%K!#^I%7!$V{F7!$V{:74!#<P/6!u~,L!tXDP!yZ&N!yZ4bO2S7!#aiF7cO2S7d!ti27MQ!#9F&t!#9F'M!#9F$tfMfhp+01Dp+01F!#9F~!#9FO!#8e&yf8O2S7e!vg%7e!#8e+!s@$O!#`-3f9!#_n5d!#N%%{f0!#N$${!#_k1=f9Q5W!#oW&Q!$^'&!#7>%:!s7'3S7feQ7!#4?&4_!sI-4_O3S7geQ7g!sE%!#8O3!#9K%h!s[+cQ7hO3S7ieQ7i!#9K2AQ1!#L>$!#9K2A!sz&x!#9K>j!t3/jO3S7keQ7k!#9K+=O1!#Kl&!#3W$=!#9K$!#JW%l!#9K;=!#9K$=!#9KK=f=!#9K%=!#Ks0!#Kd+l!#9K+6[O1S7mf|!tj%6\!#Kh,n!#9K9mQ4H!s_$!#_SJ[Q6!$@0&6[!tc$|!t5&!#9K+!tB&oO<frO4Q7n!#MN&7BQ4Nf~!#9K-~!sR%p!#9N&\!#9N2!$@U'Q7]Q7\!#9N-\!#86/]!#9N8C!~r4qO2S7rQ!#9N'!#:i1f!#:h,^f!#:g,f!#:f0^!#9N2DO!$kk$!$7,-fEO!#JX/!$3j%!#M8$sO!#5:&!#\--I!#9K$tO!$5tEfHO2S7u!#56Fu!#6v:_O!$:k02efHO!#]q2!s>%IO2S7vO!$<_DJO2S7w!teGw!te;`!te21yfK!te71yfLO2S7xO!$<ODMO2S7y!teGy!te;6!#:D/K!t^+!#91/!wt9Q!zP&O!zP4zO2S7!#e1F7{!tf4!#:A,u!#:A'N!#:A$ufNfip+01E!zK$!#:A~!#:AL!#9R+c!#9R%zf9!#9R$!s/$!#`S,!w|%;O2S7|!s6$=Q6GQ1>f0g01YVS7}O!#LI'S7~!#9y+b!#9y,;!s7'3S80eQ80!sM'SQ1Mfb!#8W-S8!s]/8!sY$2eQ82!#:5+!#99/!#:5$83!s[+dQ83O3S84eQ84!#:52BQ1!#K@$!#:52B!sz&y!#:5=85!t3/5O3S86eQ86!#:5+>O1!#Jn'h!#IR+87!#:-;>!#:-$>!#:-K>f!%&N%f>!#Jn0!#J_'87!#:-,xO1S88f!#FQ%6y!#Jc'S89!tc988Q4H!s_$!#:-JxQ6x!#:-&x!tc$}!t5&!#:-+!tB$O<fsO4Q89Q4Ng01[7S8:!t,$OfAO1Q1tQ1ZO4S8;!#:<,Q8;!y_$4NQ!sS02e!sS&<!sS0!&5i$4Np+01@!s@-!s6&!so2DO1Q1y!so&=!so0=!sS82b!sS&>!sS0>!tD-D!tD2!#3f$8?!$0=&vO2S8@!$0@0v!#:q'!#;}$!sK%AQ5v!#<Z,5v!#;B-8A!#;B'S8B!s^'yO2S8!%-A$OQ1<fHO2S8D!#<I/H!t:1!sI%EfH!#<S,H!t70!#N{+S8F!s[&IO2S8GQ!#<Y1LfJO2S8!sx$I!#<_2MfKO2S8JO!#<_6NfLO2S8!sH$!#K21S8M!#7o5OfMO2S8N!$+$38O!#7Z58NO2S8P!#7]0S8Q!u4&3;!xT,M!y%,!xC%Y!xV-!sK'N!sK/S8R!uJ2!sQ/O!sQ1S!#;i?!s_/P!s_1T!#:9E8TO2S8U!#;|7!u53!|N&!uZ=O!sK/S8V!uZ>P!sQ1W!uZLQ!s_1X!uZGXO2S8Y!uZ8!y1%S!#=z%Q!#=z28ZO2S8[!#D:4T!sX&R!sX4\O2S8]!zq8U!s[&S!s[4^O2S8_!#DjE!%w8%fT!si4`O2S8!#TzF8aO2S8b!v,1!#ha_:!$MRC!$|]K{!$|]'S8c!$P:Y6?Q6<O7S8d!#j#M!sr;:Q8c!$Mm$S8e!#jHPS8f!#j?,GQ1>f1!%uS%!#UG$!x'%f3O2S8g!&9D$9Q10f4Q!$MS08h!#Uy'!sL%>f4!#{N'!yE,!s+2!#k/1S8i!#EF$zQ1LO2fz!|e0T!#3A0jf?fqp+01Jp+01L!#EYri2U5cstr!${{$Ui2V!s5$!$|C$Vi2W!s5$!$|c$Wi2X!s5$!$}'$X!s+$!$#xO!#YT&7|!vZ$Q7|Q!#EY$eQ2?f;O1g01[SS8kf;f]!#Z/1!sF$!s]%!s2%!sa&!#Fi+2ef;O2S8lQ!#FI-c!}K%m!x@&<!s:'3S8neQ8n!#FL/c!#FL0oO2S8p!s`+8oO3S8qeQ8q!#FO+!#ES/!#FO%rO2S8s!s^&eQ8rO3S8teQ8t!#FR2CQ1!#XG$!#FR2C!s}&zO!#FR=uO2S8v!t6,uO3S8weQ8w!#FU+?O1f|O2S8xQ1AQ5i!#V_+8y!#FX;?!#FX$?!#FXK?f?!#FX%?O2O<S8z!#W~+!#Wo'8y!#F[+7CO1S8{f~O2S8|Q1AQ7D!#Wv+8}!#F^9{Q4H!sb$!#F^I7CQ7C!w;&7C!ti%~f~!t8&!#Fa+!tE%90O<ftO4Q8}!#Dl/BO!#F_+91!#Dl-91!#EA3B!#F_,92!sS02!#EA,A!#EA1A!tP%3!sr0E!~k,S94!sr04!tG4E!#Fb,95!sS05!tG-E!tG2EO!#nU+5yO!$Ov1y!#Dz+CQ5y!#FQ-y!#E@/C!#\,26bO!%G[+fI!t#1!%nP$!s`%GfI!#F>,I!s|0G!#[k2JO!#[k,8J!#>N-8!#VL+!#D]/!#ij9fNO2S9!$7rF96O2S97!#@E78R!tQ0S!tQ,U!#A~M!#8?+98!t_G8!#YU98V!t\0W!t\,Y!t\JR!#C\/99!t\G9!t\;]O2S9:!t_-_!t_,b!#JH19;!wk6W!#BC%U!#BC29<O2S9=!#J`39>!to7=O2S9?!#J`19@Q8fQ!#<z&{Q1LO2S9Af{!#<}3!v--BfAfjp+01Kp+01M!#[XwU!s+$V!s+$W!s+$!#<Y]8l!#;z$8l!#<Y+;!#<Y%]4S9Cf;Q8mQ8nQ8pQ8qQ8sQ8tQ8v!#9:%8xQ!#8uA5iQ!#8;=8|Q!#7r=7DQ!#74-!#6}0!s9$7p!#6,,93!$}}/D!y'4D!#4l1!s7$!#TJ-9DO2S9EQ9D!#4w,9D!#3y-9!#{62Q5s!#4w-E!#4w1E!t11fEO2S9FfE!#5%,E!t-0F!#5%2FO2S9!#T>,7t!}{/7uO2S9H!#L35KfIO2S9I!#Ks?8!$7+F8H!}x:7v!tY0!&]}&!s^'!#BS$KO2S9JO!#iLD!|o$!$6mF9K!t^;x!t^0yO!#iE6NO2S9LO!#iEDOO2S9M!t^GM!t^;c!t^0{O!#P{6!&R%%fP!zn4!&VK%!x'=[!x'G[!tk3!#PQ^!#N<<!%L^D^US9O!#PN%2a!%N,-9P!#OgB!#P1O9P!$;2,!%M2$56Q57O!#L5$!#OtB9Q!$vG/6GQ1Af0!%G3,5:f3O2S9RQ6JQ1=Q7NQ1Af3!sH&!wu/!w=-!#OJ09S!#9N$w!#OJ$wfPfkp+01Gp+01IO!%Ja$!$${~!$${N;!#Mr,;!#Mr,g01_<Q2?f=O!%Dv$g01_\S9T!#4z%!s@,3S9UQ18Q9!&Y7$!sH/>!sH+V!sH$VO1Q4Q!sF,?!sF+W!ta,1MffQ2C!&Dw$S9X!|g%9X!|g'!s]$!|L%O2f0Q9Wg01`<!s|,@!s|+Y!s|0gQ2C!&r&$S9Z!s|&Z!s|,@!s|'S9[f0O3i2Y2E!}2%Y!%AD&9WO1g01`VS9\Q9YQ9[!#p}/@O2S9]!s6$AQ!$}8%9^!si$Og01a0S9_!ts/0Q18!#O%%0!u%&`O!$~C$Of0Q9]Q8kf@fbO2S9aO6!sT+Q9!#}H%1Q!sw+AO1Q7~f5!tY&AO2S9bQ8kfAfc!xb19b!x^%9b!#SN&!sk+BO!$-C'WQ!%s|,!&E6$OQ1Pfj!%sw9f0Q1MfjQ2CfC!w&%cO!$-k-D!tg&BO2S9dQ8kfBfdO2S9e!#u0%!t?1B!t?+i!%MX$9fO1S9g!%O}39dQ1MfiQ2C!&u&$S9!&0V$3!#U^+!&W1$!w-%C!s7'3S9ieQ9i!#U[/j!#U[/9!$-N+CQ9jO3S9keQ9k!#UX+I!#TY$!#O;'!#U[$9l!s^+lQ9lO3S9meQ9m!#UX2J!sa&B!#U[5J!t$,!v%$!#U^99n!t9/nO3S9oeQ9o!#U[+FO1p+01D!{W&G!#oE/9p!#Cg;F!#U^$F!#U^KFfF!#U^%FO2O<!t3$!t;,!#Sv'!tK+O<fyO4Q9p!tz&5zp+01F!tv%8C!sQ&F!tv%q!tv95zQ4HQ5y!#UkK5yQ5y!tZ&5y!tv'F!t;,!tv0F!tv&{O4Q9q!#Sx/IO!#Un,rO!#Sx-rO!#TM2I!#Un-s!sS0sO!#TM+HO!#TM0H!so4LO!#Uk,t!so0t!sS8!#Uk'u!sS0u!tD-L!tD2L!w8%v!$2u&z!#H$1!s7$!#H$-7zO2S9wQ7z!$3$-z!#Fx/w!#H$29NO!#H$,P!#H$1!%wz1fPO2S9xf!%wx,f!%ww/9x!#H$2QO!$2p3TfRO2S9yO!#m_3UfSO2S9!$9P%!#CJ1VfTO2S9{O!#m/DWfUO2S9|!#E-F|O!#E-8!#Q8-UO!#Uv/}O!#rR9V!sN1!%AI2!sQ/W!sQ/O!#rOJX!t/0:0!uWF:0!uWFV!#Si/:!#u';W!sN12!uW>X!#u{0S:3!uZJY!t214!uZG4!uZ:!x}%[!#It%Y!#It1O2S:5!zD5\!sU&Z!sU66!zY8]!sX&[!sX4!zkF^!sc&\!t=67!usG7O!#KC4!#KF^!%o}-!$^v~!$^v'!%C@B9O!%GD,:8!#K?$!$_MT!v509`Q!%p%2<f1O2f!#50%8gf5O2Q8h!#5`%4!#K;9!#KA7!s+$Rf0Q1>p!#m_$LO!&CV$!{N-\!~&19Q7}O2!sU%:9fKfJp+01Rp+01TO!uP%!#]z~!#]zY!{q$5nO2ei2Z4Hex!sL%Zi2[3Hw!s3%[i2\3Hne!s3$\!#HC&!#Go$!sf$!#Ik&!#I:,t!$l3$!wb&f0Q9!&PI%9fQ1Pf0!#7d&dO2S::O!$`n-_Q1PQ2C!$5%$vO2S:;g01aNfAfcf0O3!#HQ':;Q1Pfh!sK&<!t-%:<Q1P!sA$!t/%bO!$P509d!td+Q1<Q9c!te&!&{D%f0O2S:=!t],!#F|+iO!#F|+B!s7'3S:>eQ:>!#F|/i!#F|/:!&<F+BQ:?O3S:@eQ:@!#F|+H!#Ez+@O!#F|':!$om'fkQ:AO3S:BeQ:B!#F|2I!#G_+O!#F|2!#G~2!#F|9:C!t9/CO3S:DeQ:D!#F|+E!#F|$C!vL&!#Co&!#Kh$:E!#F|;E!#F|$E!#F|KEfE!#F|%E!#E+&C!t;,!#E+/!tK$O<fxO4Q:!&=J&5wp+01E!tv%8A!#qW-S:F!#F|9wQ4HQ5v!#F|LvQ5v!#F|&v!tv'E!t;,!tv0E!tv&zO4Q:F!#E1/G!#FO,:G!#E1-:G!#E1,F!#E11!&i;$!so/J!#4;+S:!#F~-Q:H!sS8!#FO&:I!sS0I!tD-J!tD2JO!#u<+7J!#FL2JO!#FL1JO2S:JQ7J!#FL-J!#ED-:J!#FL27bO2S:KQ!#FO'N!#FO1N!t41fNO2S:LfN!#FO,N!t10L!#FO2OO!#FO3RfPO2S:M!#?14SfQO2S:!%PU%!#EK+y!#>V?9z!#F7FzO!#C^DS!#9Z0O!tp/8!%gx29}!tdA~!tdG~!td:9B!#E&:U!$;T1!ta/:!#GA@:2!#AVF2O!#DK>Y!#B]%W!#B]5P!x@5!'#a%fX!#gp2:!xX$!$?q2:5O2S:S!u:?!#{EF:6O!#Cj4!#3j&!#Cm86Q10Q!%c[-4O2S:Tf2Q!%cV'f1!sA&3O2S:UO4!%cdv!%_U%>!$:3&vO2S:VO3S:WQ4w!%_n+!s:%X!#Cm%!szA:XQ9O!sa&:W!%c3&l!wQ+Y!%`Q+7!$;>Y!%dRLEO2S:Z!u-'!%dJ96O6!tYF!%dDU:Z!%dD/O6!$<sB!%dUGc0S:[!w_&6>O3S:\!w_I\Q9OQ:Y!wD+!#HxLi2]4__x!#c,$]i2^4__x4!s4$!#f8$Q!{Y3!#Bc%w!#D?%!yo$!$DZ%:!#NP$wf!#CC&!sR&!$>c%4O2f!$VK+5Q!$>`/Q!#hz-3!|E%!%1q%:^f5!#4?2!#Iz9]!s+$^!#J-$!#J$'AQ1L!#I[$A!#S95ZO!$Lj02CfZ!#An$BfHp+01Pp+01R!#J+w!$$zi9h!vH%9hQ!#He$e!#iE&9eO6i2_7Hlrang!#J'$_i2`3Hex!s3$`!#hq%\f0O1i2a1ei2b1nn2001124!&0,&a1112b!sX$4Q4QQ9U!ww0dQ2C!'bn$S:!$-i%:_!#T[&?f!&9a+2Q9\!#={%2;!#pR+:`!su/Q4cQ2E!sv'!&w?%:!&w?';!sv,S:b!$@U,bf=O!#L,/1PQ4!&LL-:!#JV%:c!#L=-!#}:$>O2S:dO2S:!&ut%!#LG%TQ1P!t\&!sp/fg01cS!$p5&Q!&Oa$!{C+>!s7'!#kN&4e!sB-4e!s>'p+01D!#Id$!%O1$!#Jc%g!sT+gQ:g!#l<+!#J\&EQ1!$?s$!#JY2E!ss&|!#JV>h!t+/hO3!#JO+AO1f!#^~%6z!$=u+:i!#JI;AO1Q6z!#JEIAfA!#JE%AO2O<!$/#5:i!$@x,qO1S:j!}n$!tb%7r!#FS%!$>2$:k!te9:jQ7r!$@vJqQ7!$Ek%Q7q!#J3&A!t6,!#J3/!tF$O<fvO4Q:k!$0p1!s3$C!#HM1CO!#HM+5t!#HM1!s7$!#HM-5tO2S:lQ5t!$>n-t!#GB/l!#GB+8AQ!#HB'G!#HB1G!t%1fGO2S:mfG!#HB,G!s~0m!s~-!%B,,9I!#F=/!%^n%!#AZ'8!$-~@8!$-t@8L!#F58!$@,/9K!tB2!}g%MO2S:n!tL@!sO%NO2S:o!#CvFoO2S:p!ta9L!ta0M!ta51y!#KW$q!taC1y!#Kf$r!taGrO2S:s!#Gp8?fPO!#g[/2?!&qn$!ti02?fRO!#IH@2?fSO1!t]F!sO%O2S:t!ta29:Q9;Q9>Q9@Q9QQ9Sf0Q9Af{fTfop!$>5+!$+,Yi2c!&PQ%!#@X$ci2d!s7&!#=,$d!s+$!$+Op:fQ1PQ4!$R9,S:!&3C%:uQ1P!sG$!zO-!'Eg%O!#]M+:!#]M01MQ4fQ2E!$'c%:!%wz%:vQ!#]R8f!sM%w!#7S%?!s:'3S:xeS:yQ:!$n@&4gO2S:z!sO+4gO3S:{eS:|Q:{!#9b+!#8m/!#9b%}O2S:~!sa&hQ:}O3S;0eS;1Q;0!#9o2FQ1!$o=$!#9o2F!t$&}!#9o=;!s'$3!t9+;2O3S;4eS;5Q;4!#9|+B!#B]$@O2S;6Q1AQ7!#ZC&!$->$;!$s`<BO1Q4H!s,%!#:1GBf!#`%%fBO2O<S;8p!&cq%!t>&!#8N/!tN&9O<fuO4S;:Q;!$s~,9DO1S;!sO$BO2S;<Q1AQ9!u2'!$&~$;=!u29;!t_$9D!u/KQ9DQ9D!tk&9D!u2%>p!&dO%!t>&!u20!tN&?O<fwO4S;@Q;=!$S:4!#}k%;!$Sl-Q;AO!#\|2E!#^B,;B!sS0!'{c$!$rv+8?!s`0H!#H>+S;!#;u-Q;C!s`-G!#<71G!#<7,71!#<7171!#<717!ub$DQ71!#]^-1!#;7-;D!#]^3!sQ$!#<?&K!#<?1K!#<?1KO2S;EfK!#<?,K!t-0!%CF3LO2S;FQ!#<I'8N!#9J/!#u<8QfOO2S;GO2S;H!#Wx>!$BnF:!$Bn:8T!tY08!tY2!$RG2!#|2H:O!taGO!ta;X!ta09!ta>S!#]c0!ta>9B!#_5FB!ta:2?fTO!#<`2!$=O$!#<`1V!|{%I!#<c@W!#<cJW!uM21!#_51X!#^^%V!#_54;!#B&/:P!tz2:RO2S;K!x4?5!tr@!#_M/!#^a2!#^^97f1Q!#^8~!#^8$vO3S;L!#^,+!#YR'!s@%M!s-&N!#YZG;N!#^;+;LQ!#^'g{Q6@!sdE!#~W-!&E~[!ur%;M!#\F$;O!ujIO!#\F[!s+$]!s+$!#\01!#AC$!+2,&!#B5$;P!z~$Mf!&t|,!sE/!%[h%;QQ1PQ;P!#\N91O2!$t0,2!#VX$;R!#\Q7Q2<f4O2S;!$bV%;S!#\RQ!#\L+@!$#N$:3Q2EfX!#@I%!$#-$Op+01Q!$^&_!&Ax$!#F]@!#\4i1MQ4dQ2Ef>!w<%T!v9&TQ!#Xa$eQ2;f>O1Q9Cf>Q:wQ:xQ:zQ:{Q:~Q;0Q;3!#CL%;6Q!#C%A7EQ!#BG4!#B5&!#B2%;<Q!#Ac=9EQ!#@}4!#@k&!#@h$!s<'!#?+-!#A;%U!#@,08@Q8BQ!%2a$8DQ8FQ!%1]$8IQ8MQ8OQ!%/['9K!#6L/n!#6L'!#PE/!#Q>8OO2S;V!#8?E;V!#8;99!#uC/:!&#k+!#P0/!#Q%8RO2S;W!tLGW!#;D<Q!#;D3R!#;D,!#O{/!#;55T!#;5JT!#;5;8!%Ik/8a!tJ+!$ht/!tJ3;J!unGJ!tB4!#R#&1>f|!$W5$|fUfpp+01Lp+01N!$W5_!~9G!#QpQi2e7Hd!#fi+eO3Q4QQ:`Q:bO2g01e5S;XQ29p+01AQ6[O2S;Y!#?'%!s6'ZQ17fzO1fwQ!#Pr$!#PS$!#Ov$!#Ni$!#Lg$!#Ja&!}5+!|eJ!ye&;fJ!ye2;fK!#B'4;fL!#C[A2;fM!yqI!sO$!yq;!~908!#~|+9!%v$>;G!tF@!#I%/!t:,:o!t:/;!%8u2!#36$PO!$?o@!sL%QO2S;!$cuF;[!uo::r!t[0W!t[51yfS!t[E1yfTO2S;\!t[G\!#3k<S!#3k3T!y+5!#HF%!#3w@V!y+B;I!#6e8=!v/0!%B[2:P!tF@:R!tBAK!tB1!$hBu:8Q8c!#E/,8e!%7ZO;]!$fd/9^!#p[%!%w|$!$fZ/>f3!%7+>!$fZ2;^!#6K$~!#6K$~Q:RfRp+01Np+01P!#6Lfi2f!#aO%!'4R$fi2g!s7%3!'2/$g!s+$!&7Ng!#Ao&;ZO2Q1>Q;Z!$xy&f8!#a|%!'$>/28Q;YQ!#6^'O3S;!'o62!%4@$3?Q;ZQ;YO2!'Yq$6Q;!&7;%!sy6!#7s$BQ6xO2S;`!#7s%!s6'aQ17f{!t;%b!t;2{!t;+aQ;`!t;-!sO$!'1/]}O!$CK%;cp!$=-%!'&x$;c!'0^/AO!'04-p+01Cf!+Np$!s2,!'0d-B!sV4DQ7\O2S;d!sZ&!s6'eQ17f}!um%fQ28Q9h!sg';f!'0H5;g!'0H%1Mfh!#KK,2E!+[9$!t|';g!'0T2O2S;hO1Q2GQ;h!'0CM;!+\g2}O1O1S;j!'_V-!x8$!#=2$2KQ9gQ1OfhO!+\q,;!+\q5!wi0;f!t5+;j!xZ$eQ;d!xZ,!vh+EQ7q!wA+!s3&17f~O1!+m^$1faS;kQ1MfkQ2C!+$3$S;lQ2?!%U:$!sn'F!$~{$!sn%!s3&17p!#dk%3S;mf0f8f6!|/7!xZ/D!xZ';m!|G$!t8+;m!x-3S;n!vj/;m!'_j&!sV%l!{@-n!|U9!tG/E!y{4G!%$X$!uI%!s3&!uI%A!uI%!+B[%flQ2Cf!$EL$;p!sr';o!t~5!+As/;o!t~+!sV$p!t~-q!}@ap!#z0&!}C$rp+01J!}C,r!}C0F!un4HfFO2Q7s!v=0G!sM4I!%Z%$!v=%!s3&!v=%C!v=%s!v=&nQ2CfG!v=%t!sr';s!v=5uO3S;v!}H,m!}H1F!}H'FO1Q;v!}H7w!}H&w!}HOx!}H1!u8'1!}H3G!{A%!':\'n!':\,m!}T0x!}TCu!xw0s!xw+!v8$t!xw,!wH/H!wH4J!%>m$!wH%!s3&!u6%D!wH%y!wH&oQ2C!+%/$!so';y!#5d31Q!#JA'!%q^$;zQ7u!tQ0I!tQ4!&P[$Q70!tG&E!tG%{!tG&pQ2CfI!tG'IO1Q;{!xf5|f!#sw'Q!'b|$!#Zk%I!s7'3S;}eQ;}!sM'S!t'%!#sx,S;~!s]-;~O3S<0eQ<0!#u\+O!|',!{4$!#u_$<!t=,rQ<1O3S<2eQ<2!#uY2!sa'H!#u\5PQ!sE/!#u_;<3!t9/3O3S<4eQ<!#uY,L!#\6$!#EQ%;F!$NK-S<5!#YS;LO1Q4H!s,%!#uVGLfL!#uV%L!$-{&J!t;,!#sG/!tK$!sI%@O4Q<5!$0y,bO1S<6p+0!%r#%Q:K!s\&!$ow$<!#[V9<6Q4H!se$!$0~JbQ7b!$0~&b!t^'L!t;,!u%0L!u%,BO4Q<7!$ql,9v!s3&NO!#[j0N!z7$!#sp$8ZO!#sp08!&RW'!#s;%8ZO2S<8Q8Z!#sp,8Z!#rh-<8!#sp28\O!#sp,R!t21!'zu$!#sp,RO2S<9fR!#sp,R!t-09!#sp2SO!$RM-;!#nt3;!#nt6;!#nt$!#So@!#nqI;!#nqDfV!u#%!tc+!$O?$fWO!$n_2!$O&%fXO!#Q:@!sN%[fYO2S<:!tuF<:!tq:!#Sa$X!to1!s;%Y!tm4!s>%ZO!#T\F[O2S<;!tiG;!ti=1yf[!ti41yf\!ti71yf]O!#TjF^O2S<<!tiG<!xG;?!'%x%!#Tj-^!z#5?f_!z#C?f`!#acJ`!z#Ba!#ur%_!$UR2<=O!z?6b!sU&`!sU4>O!zW9!+Ac%fa!$sNVd!sc&b!#w`4<?!wSG?!us4;]Q!#So%p!$g3$!$L'%I!t~'faO2fY!};$!|g$!#cLk!'cg$!#Sho9HQ1>Q7u!#S`'?!#S`:zQ7uQ;|O3S<@!#B4/|!#B4$7uQ;z!#B0+<!,,-%!#SX;!%I\$<AQ9I!#A2/J!#A23L!$,V$7!#BS&FO1O3S<!+yZ&qQ2C!#cq%!se&<!+yT3S<CO3S<D!u//<C!%6b%IQ<A!u/-!sK$!#J2`!+~U'<Ep+01O!#J2'<E!#J2/K!ub4!%z/$<FQ8J!v40L!sP4NQ75O2Q76!v4&!+|h$<G!v4&sQ2C!#fX$!se'<G!v45HO3S<I!#J$+r!#J$0!#gU$!tw&<I!#J$5<J!#J$$<J!#J$M<KO!#J$3H!#J$6L!y?$!#J$+s!#J$,rO!#J$,<KO!#J$@<I!xi0H!xi%8JQ<F!#T[5NfLO2Q8K!wI0M!wI4O!$kg$7K!u:&I!wI%L!wI&tQ2C!#j/$!se'<L!#Xj4O1Q;k!wE&t!wE1!sb$S<M!#jw%!tG-fMO2Q8N!tn0N!tn4PQ7bO2Q7c!tn&J!tn%N!tn&uQ2CfN!tn'NO1Q<N!#ZZ5<Of0fA!~w9!{3/!v>+<OQ28Q!u,,<O!'dI3<P!wU0O!'i{&!sV%M!}D-P!#3M8!tG/!uo6fNO2Q9!#O>0O!sM4Q!%8=$7{!v>&K!v>%Q!v>&vQ2CfO!v>'OO1Q<Q!v>7R!|N,u!x/1!v{$S<S!tt'<R!v$5T!v$0R!v$+!sV$S!v$-!sO$!#4F`!wi$vO2S<Up+01T!#4F+U!vp0P!vI4RfPO2Q:M!vp0Q!sM4S!#I7$8[!vp&M!vp%V!vp&xQ2C!#{'%!se&<V!vp7W!vp,w!vp1!x}$S<X!tt'<W!vp5YO2S<Z!#4F%Z!#4FN[O!#4F3M!#4F6Q!|l%!#4F'x!#4F,w!#4F/[!#4FBY!xm0W!xm+!uS$X!#WH6;!w>7fQO2Q:!~o1R!sM4T!#M0$8]!uS&N!we%!+\F&yQ2C!$#X%!se&<!+\E6<]!we,x!we1!xJ&!tq%<!+\T3O1g01hIS<^!{,`!,$7'<_p+01!,$:+<_!vF0S!uw4!%AB$<`Q9z!vI0T!sP4VQ8`O2S<aQ8a!vL&!+~z$<b!vL&{Q2C!#O`$S<c!sk'<b!#<S4dO3S<e!vR,z!#Ft-fQ2E!$Tc%<g!u''<e!{<5hO2S<i!{<&i!{<Oj!{<5PO1O1S<k!{?3T!}{%!{?+{!{?&S<lQ1O!&W0%<m!{E+j!{E/!t3%p+01B!t>&!#_S$!wM$MfzQ2C!u`'nO!sT&f|!{V&!zk$!v=$y!yi1!zN$S<o!{q%O3S<pQ5;!yCMO!yC+q!xF$O2S<r!yF'q!yF0!|?6fRO2Q9y!yC0!ym6Q8^O2Q8_!v}&O!y@%sQ28Q<n!sZ'<s!|[7t!sK$o!tN'<t!#BD6u!xf&u!xfOv!xf5OO1O1Q<p!xd1Sp+01R!xd,z!#4},!&o8$<wQ<pO4S<x!xe$vO1S<yO2Q<r!t,$U!wU@f0!w5&!wZ+Q!wZ&!wD0!}:6fTO2S<zQ9{!wG0U!sP4WQ9<O2S<{Q9=!ua&Q!wJ%|!}d&|Q2C!#Z4$S<}!sk'<|!wX7~!}a,{!zJ1!~L%=0!t}'<~!ws6=1!ws%=1!wsN=2!ws5Q!}[$=3!|f,D!|f0!u8$}O2S=4!|[&~!|[&TO1Q=0O2S=5!|A$=6O3S=7O3S=8O3f0Q9_!wu,!#9s'eO1S=9!si&!zo$gO2S=:O3!sS,!xU+f0Q=8O3i2h1l!~]$h!s{9dO1S=;Q3?Q9zQ<`O2S=<!sw8!u9&0Q=5O3S==!t,$!t$?bO1S=>!v&&!wT$cO2S=?!t+>!t2+3?Q9{Q<zO2S=@O3!tB$!t?@<kQ3?Q8aQ<aO2S=AO3S=B!t6B!uH,4O3Q!t6C=A!suH!s+&=3!u:$=Q<{O2S=CO3!t42S=D!sQ,!tW+6!#6B$i2i3cw!w~%i!tS0<!tS7!sq4Q=C!s/'4Q==!s{%O3i2j3cwd!s}$jQ5T!u<8=BQ=?O3S=E!s7'<Q=:O3S=FO3S=G!tO6f0!tN?!s/&@!um$!s$'!v~%S=H!tU5=!#:<&=?Q!tB%IO3S=JQ!sS7<k!sS'AQ=I!|[%KQ=HQ4!vH,=KO2Q=Jg01hcS=L!s]&!sW%4O6Q=GQ!s<%!uq$Q=F!s<$!v20EQ!{|$!|z$!sR&E!v7&4O6f}fIO6p+01CfLO6Q=>fAO6Q=;f<O6Q=9f7O6!{y$hO1f!&^J0!#74%<iO1S=M!uM4!sz$!v,,!s/$f}!tV$!ub%NO3O3eS=OQ=Oi2k1bn0112k01!#5$$pB212kQ5;Q<xQ<yQ<^Q13!s%$T!s/'!+`7%iAS=Pp+0!tB%Tf1f0!#9g+|!#9g,{O1O2O5!%j#-=7O2S=QO3i2l2di!xJ$lO2i2m2l!s4%m!$\U&!tO,9Q1WQ!tA%!#@d%!&-t$f0Q<m!t-2NO2S=R!yL&l!$_+&!#v%'zO1!#l{&fS!s7'3S=SeQ=S!#v%+<fO1S=!',w+SQ=TO3S=UeQ=U!#uu+Y!#;N1!#uu$=!',J+|Q=VO3S=WeQ=W!#uu2Z!sa&R!#uu5Z!t$,RO!#uu<=X!t9/XO3S=YeQ=Yg01ja!s?$3!w^%!%=X%!'on0=ZO1S=[g01kLS=\Q!,o[N!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Q_O1!s$~!s$~!s$~!s$~!s$~!s$>S=]Q!%kG$O2S=^O!${B%!$#+%=ZO2S=!,@a$!,oA$H!s[%`!#~E%WO2S=aO2S=bO3!$&_,9!-+x$3!#Q\$0O!-,''1kc!t0&3;f1!sI$f0O1!tF&3f1f0O3g01l@!s1$2O3i2n1ypB012n!s+$5Q=[Q=_!$'TI=ZQ=Z!#98%=ZO2O<Q=^Q=bg01lc!#;o&!sj+0g01mIQ3;!s%&1Pg01miQ=]Q=`!sl'`O2!vQ&Q=a!$/'IWf!#:e%fWO2O<OBO<!$0Y+V!$0Y$!$cT%!vw%!'y7$!s=%!wa$c!$0`;V!$0`$!'y=KfVf!'y;%fV!$-:&T!t;,!$-]/!$]~$!$1'$O4Q=c!$0`+:QO1S=dp!#VP$!u0+Q:Q!u1+!$sj$=e!u19=dQ4H!sm$!x:J:QQ:Q!tm&:Q!tf'V!t;,!u10V!u1,LO4Q=e!$0[%VO!$0[0!sN$!sB&X!sB2!,>,$!$/j$!'h:1f!'h9+!wx%[O2S=ff!'hB,f!'hA/=fQ!$/j1!$0q-!#?R%]!#?R3g!$2=1=g!tF1!s7$S=hQ=g!$2=,=g!tI0!+Cl2!t<&^!t<2!t^/<=!tG2<=!tG2<=O2S=iQ<=!tG-<=!tG0!'}12Q<>!t3-f`!vr2`!vr2`O2S=jf`!vr-`!t-0j!vr3aO!$3^0!'$=$!$3^-c!#FI$!$3^0dO!$3^Ce!$3^JeO!$+]@ffdO!$+E5gfeO!$+,8hf!,hy%!$'pAif!xy$k!tuF=kO!$3^>fO!$3^5gO!$3^8hO!$3^FiO2S=!+I_F=lO!$3^>iO!$3^5jO!$3^8kO!$3^FlO2S=m!tiGm!xG;?fk!z#2?!,'B$!$3^2m!z#C?fn!$3^Jn!z#Bo!~E&m!$2U5!z<22!#Mv$Pfn!sR7!zQ4!#h+%Pfo!$3XU22!sc&p!$3X4=n!wMGn!um3!%|q$!s%8!#9I&!s%3g01nLS=oQ4jg01nlS=pg01oXS=q!sD$20AS=r!s1&j!s-%1K!#7='sg021iS=t!st$]O2S=uO3Q!sc$Q!s<&\O2S=v!s4'ZO2S=wO3O3g022RS=xO2Q!tN$Q=p!s_'u!s/'r!s+$sQ=vO3Q!s]%S=yQ!s[8!t-%^O2S=zQ=yO3!sM9!sy+z!tw,v!sj1[O2!t;&!sk'!$fq%!#\C&Q!%g-6!%g:46O2f8!%g7,!s2/!%gO0!sb/:Tf8!sm08O2f5!sU,O4f3!t;67!t;=O4!%19Cg023>S={!$i5N!%ec9:O6!&|4C5!%1v'!%ho$!%h1'EO1S=|O2S=}Q!+Ig'S=~!%1:,!%0&U=~Q4w!%fE+!u0;;O6!%2EF!vDh<!vDC!+Mg$=}!upb}!up2B!%k|z!+S-%!x8+C!s+'D!#M}'2!wFB=!%l5G!tje=|!t[F>!t[~9O!t['G!tVD?!tV~!tV,!ww+D!wrJ@!wr~4w!{^,!tN;A!tN{!%t+$!%;S'!tN;B!%sy{Y!%sy;!#6SJ!%xZ$=`O2Q6>!+X~1!s$/!%=wQ^i2o4__x5!s4$oi2p4__x6!s4$pi2q4__x7!s4$qi2r4__x8!s4$r!s+$!&=}%i2s4__p!#k$$si2t4__p!%t7$ti2u4__p!t-%ui2v4__p!t-%vi2w4__p!t-%wi2x4__p!t-%xi2y4__p!u-%y!#A<U!#N<$f!&\T+6!%OT,Q6!%OU$!'Oa$!sQ&!#Zp%f2f4!#NT,4!#NT$;R!#D^$!$yn%f9O2S>0!%ns$=Q>0!+NP$!#OT&!sD$1!$vB$=Q>1!'Z}$!sN$E!sl,!#DL$f9O2!%fp+f:Q!%vZ1!s<$9Q1PQ=`f:!&\F$!#E[+!s+P!%vo<o!s+$p!s+$q!s+$r!s+$!&B7%!s+$s!s+$t!s+$u!s+$v!s+$w!s+$x!s+$y!$RZ'W!'Un'pQ1rO2Q1>Q=n!'97%>!#H;&foO2S>2!s=,?fp!&e`%!s5$;fo!s5+!vx$!+EK+A!vG%!#I8%!#HE&!#UL2!sh&!s~&>2Q=n!%8S$WfCfAfBfDfcfdfg!&{#$Sp+01fp+01hO!$S#$!$TG$!$T;Yi2z!%%6%!#vK$zi2{!s7&!'8l${i2|3z!,7$%|i2}3H!s3&}i2~3z!,7S%~i303H!s3%!%&%%!$U9M!&m7%!$U;7!#rn&8^O1Q=\Q!#db$!,%[$3S>3eQ>!'Xf$!sL%`O1S>4!#w%+!-cz+!-Y%$p!'DU$_f0O3!sC2!&ci-VO!&ci&}!#xk%O4!sr8V!-Yx$fV!#dv$!sw3!,5T&!&U2$Of~!&es2!#{:$!$%Z&!$9M&!,/E$>5O3S>6!~I$4}!sY'O1S>7i312dxn101125!$1E%3100Q>7!s;12!s;%i322e!sV0113200S>8!sY2112000Q=Q!#z-%bQ9_!ue$!u&+p!&C;&W!w&7f0Q!sz?i331opB0133!t#4Q=?!s}?!x9;Q!&9#$!wE@!x>%f}!wE8p+01GQ!w/&!v_3!vt?!vn5!vV+!uU6!'[8$!uTI!u2/!s9$Of|!u2<F!$%y%!$3R$!z$$Mf~Q2C!$k,&Q>!$,r$!uTO!u?>Q=:!u@@!tq6E!tq0!wT$Mf}Q2C!$ml&!sQ,@!$C\$!t}=!th-4<Q1WQ=RO2!vP0S!vP%zO1O4fUO6!yC&S!yC&SO1O3f|O6!~Q0TO1Q<lO4fV!sW+TQ1_Q>4O3p+01BO6!#4-+TO!$M=$6i341HpB2134!v,&!$'{$!$?{%!t[,RO1Q<w!$+$0<pO2O3eO4O4!$?r,6Q=2O1f0f1!s2$MO1eS>9Q>9!$-{6!#Sn$i352W4!v3$5i362S!s2%6!#q~$n21110000!xJ&0000i371a!u-$7i382W!vp%8i392S!s2%9!sc=!s^':2W2!sR$:i3;2S!s2%;!s^E<2W1!sR$<i3=2S!s2%=!s^+0!s^;>3HvD!s3$>i3?3HvL!s3$?i3@3Hw!s@%!#;C$[i3A6Hbits!s<%Ai3B6Hcode!s6%Bi3C5Hlen!s5%Ci3D!sU%!sx%Di3E!sU%!s6%Ei3F!sU$!s5%F!,>?cLO2S>:!$BH$>:!$BHM>;!,>?45P!$L@&>;!#bu&!$T_$ei3G2_H!v~$Gf0O1n10212k12301!#7?$!&6:,k!s+$3i3H2!+vZ$3!#=B$mi3I4Hex!vJ%!#=P$Z!sz$A!s+$B!x$'0!x$6013!zK%C!sL+!y-:!sL$D!s+$E!xz?!sx+F!sxCi3J5Hdw16!sU$J!v4$e!t%Ci3K4Hdcr!s4$K!t1=i3L5Hl!t''L!t'$_!v$Ci3M3H!$8D$3M!u5B4i3N4!,P#&3Ni3O2!,O{$3O!z>K!-tD$LfKfJfIfD!-tD%><O!$E`,17!-rA$!,w0/HfGQ1h!-r_+!$[Y'><!yx4P4H!$Am%3!#Nw$j!uO7!#7k$!u|'Q4H!$CH%3!#Na$i!sZER3Hn!t5%Ri3S3Hn!sf%Si3T2H!yN%Ti3U5H!vR%013Ui3V3Hlc!s3$Vi3W3Hd!su%Wi3X3Hwf!s3$Xi3Y3Hd!sZ%Yi3Z3Hl!s3%Zi3[2!ss&[i3\2!tO&\i3]2!tN&]i3^2d!s2%^i3_2l!s2%_i3`2!s{&`i3a2!sz&ai3b7symnex!s7%bi3c3sym!s3$co").
Qed.

(** Every distance code 0..29 has a code in the fixed tree, by the same
    reflection as [lit_coded]. *)
Definition dist_coded_b : bool :=
  forallb (fun i => match code_for fixed_dist_lengths 15%nat i with
                    | Some _ => true | None => false end)
          (seq 0 30).

Lemma dist_coded_ok : dist_coded_b = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dist_coded : forall i, (i < 30)%nat ->
  exists cw, code_for fixed_dist_lengths 15%nat i = Some cw.
Proof.
  intros i Hi.
  pose proof dist_coded_ok as H. unfold dist_coded_b in H.
  rewrite forallb_forall in H.
  specialize (H i ltac:(apply in_seq; lia)).
  destruct (code_for fixed_dist_lengths 15%nat i) as [cw|];
    [now exists cw | discriminate].
Qed.

(** The match arm at the STATIC trees: four of the five parameters discharged,
    leaving exactly one hypothesis — [DcodeRange] for the distance, which is
    proved for distances below 256 ([DcodeRange_lo]) and witnessed but not yet
    Qed'd above (see the build-pathology note in section 2). *)
(** UNCONDITIONAL.  [DcodeRange] was this corollary's last hypothesis and is
    now discharged for the whole window by [DcodeRange_all], so the static
    match arm quantifies over nothing but the symbol's own shape. *)
Corollary cb_step_emits_ref_static : forall sym symnext st,
  bw_wf (c_bw st) ->
  cb_dist sym (c_sx st) <> 0 ->
  0 <= cb_lc sym (c_sx st) < 256 ->
  1 <= cb_dist sym (c_sx st) <= 32768 ->
  exists bs,
    bw_stream (c_bw (cb_out (cb_step sym symnext static_ltree static_dtree st)))
      = bw_stream (c_bw st) ++ bs
    /\ EmitsTo fixed_lit_lengths fixed_dist_lengths (cb_sym_of sym (c_sx st)) bs
    /\ bw_wf (c_bw (cb_out (cb_step sym symnext static_ltree static_dtree st))).
Proof.
  intros sym symnext st Hwf Hd0 Hlc Hdist.
  assert (HD : DcodeRange (cb_dist sym (c_sx st) - 1))
    by (apply DcodeRange_all; lia).
  pose proof (lcode_range _ Hlc) as [Hli _].
  pose proof HD as [Hdcr _].
  assert (HnL : (Z.to_nat (length_code (cb_lc sym (c_sx st)) + LITERALS + 1) < 288)%nat)
    by (unfold LITERALS; lia).
  assert (HnD : (Z.to_nat (d_code (cb_dist sym (c_sx st) - 1)) < 30)%nat) by lia.
  apply (cb_step_emits_ref sym symnext static_ltree static_dtree
                           fixed_lit_lengths fixed_dist_lengths 288 30 st
                           static_ltree_codes static_dtree_codes
                           Hwf Hd0 Hlc Hdist HD HnL HnD).
  - apply lit_coded, HnL.
  - apply dist_coded, HnD.
Qed.
