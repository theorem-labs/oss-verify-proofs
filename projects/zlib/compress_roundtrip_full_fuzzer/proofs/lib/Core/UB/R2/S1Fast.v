(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.S1Fast — Z1's S1: one [fast_trip] equals the slow trips for its symbol (            ,           ;          
      item 1, pc-inflate        item 3)

    STATEMENT r2 (r0          reviewed by pc-inflate       ; r1         ).  r1 adds pc-inflate's bits bound (premise: slow bits
    below 8 or below [s1_lcons],        's PEND at LEN; conclusion: slow bits below 8, so the give-back is exact) and
    relaxes TabOK's sub-table bound from code_bits <= op to root + code_bits <= 15 (what        's tab_ok gives).
    r2 adds the length bases' value bounds ([lenval_ok]: 3 <= base, base + 2 ^ extra - 1 <= 258; term_ok's).

    The slow machine is pc-inflate's [ivar_slow] ([ivar_ref] without the fast path) run as [Steps] (R2/ZSem).  A fast
    state [f] (InflateFast's [ffs], under the loop's environment [x]) stands for a slow state [v] in mode LEN when they
    write the same output and read the same bit stream:

    - THE BIT-STREAM RELATION ([FR]'s fr_* bit fields): the fast reader is the slow one plus the whole bytes it pulled
      ahead: with [n = f_in f - ir_next v >= 0], [f_bits = ir_bits + 8 n] and [f_hold = ir_hold + sv(input, ir_next, n)
      * 2 ^ ir_bits].  The slow hold is clean ([0 <= ir_hold < 2 ^ ir_bits]); nothing is assumed about which bytes it
      came from, so a slow hold carried over from an earlier call's input is fine.  inflate_fast's final give-back
      (Z1's final step, pc-inflate's) reads its answer off this relation.
    - THE OUTPUT: the same output array, [ir_put = f_out], the room [ir_left = x_end + 257 - f_out], and this call's
      written count [ir_out - ir_left = f_out - x_beg]; the input array is [x_input] and ends at [x_last + 5].
    - THE REST of the inflate_state is [s]'s (fast_trip reads [s] only through [code_at]), up to the fields one
      symbol may leave behind: mode, hold / bits (in the registers), length, offset, extra, and the aux fields back /
      was (the fast path does not keep them; only TYPE's back = -1, which arm_LEN's fast branch sets after).

    The tables must be REPLICATED: an entry at index i depends only on i's low [code_bits] bits, in the root table and
    in every sub-table ([TabOK]).  That is what lets the fast lookup (with at least 15 real bits) and the slow DECODE
    (with the bits it has, zero-padded, accepting an entry once its code_bits fit) pick the same entry.  [TabOK] also
    pins the op classes the two decoders must agree on: a root entry is a leaf or a link (op 1..15, code_bits = root),
    a sub-table entry is a leaf, and a leaf's op is 0 (literal, length table only), a base (16..21 for lengths,
    16..29 for distances, op & 15 extra bits) or has bit 64 and not bit 16 (end of block when bit 32 is set too, else
    invalid; zlib's 64, 77, 96, 202).

    Premises the fast loop provides at each trip: [f_in < x_last] (6 input bytes, enough for one length / distance
    pair) and [f_out < x_end] (258 bytes of room).  [is_sane s <> 0]: zlib's inflateResetKeep sets sane = 1 and only
    inflateUndermine changes it; neither harness calls it. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
Local Open Scope Z_scope.

(** [k] input bytes from index [i], little-endian. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Fixpoint sv (inp : arr) (i : Z) (k : nat) : Z :=
  match k with O => 0 | S k' => arr_get inp i + 256 * sv inp (i + 1) k' end.

(** The inflate_state with the fields one symbol may change blanked. *)
Definition iclean (s : inflate_state) : inflate_state :=
  iset_was (iset_back (iset_extra (iset_offset (iset_length (iset_bits (iset_hold (iset_mode s 0) 0) 0) 0) 0) 0) 0) 0.

(** The icall with the fields one symbol may change blanked (the output array and the message). *)
Definition crest (c : icall) : icall := icset_msg (icset_outbuf c (arr_make 0 0)) 0.

(** ** The tables *)

Definition is_link (op : Z) : Prop := 1 <= op <= 15.
(** Leaf ops.  Length table: 0 (literal), 16..21 (a base with up to 5 extra bits) or the class with bit 64 and not
    bit 16 (96 end of block; 64 / 77 / 202 invalid).  Distance table: 16..29 (up to 13 extra bits) or that class (64).
    The extra-bit bounds are what keep one trip within inflate_fast's 6 input bytes (15 + 5 + 15 + 13 = 48 bits) and
    the length extra within its single pull. *)
Definition leaf_ok (lens : bool) (op : Z) : Prop :=
  (if lens then op = 0 \/ 16 <= op <= 21 else 16 <= op <= 29) \/ (Z.land op 16 = 0 /\ Z.land op 64 <> 0).

(** A length base copies between 3 and 258 bytes (       's term_ok has the same two bounds): [copy_do3] assumes at
    least 3, and the 258 bytes of room the fast loop checks cover every match. *)
Definition lenval_ok (lens : bool) (e : Z) : Prop :=
  lens = true -> 16 <= code_op e <= 21 -> 3 <= code_val e /\ code_val e + 2 ^ (code_op e - 16) - 1 <= 258.

Definition leaf_ok_e (lens : bool) (e : Z) : Prop := leaf_ok lens (code_op e) /\ lenval_ok lens e.

(** Replication of the [2 ^ n] entries at [base]: an entry depends only on its index's low code_bits bits. *)
Definition rep_on (s : inflate_state) (p : codeptr) (base n : Z) : Prop :=
  forall j j', 0 <= j < 2 ^ n -> 0 <= j' < 2 ^ n ->
    j' mod 2 ^ code_bits (code_at s p (base + j)) = j mod 2 ^ code_bits (code_at s p (base + j)) ->
    code_at s p (base + j') = code_at s p (base + j).

Definition TabOK (s : inflate_state) (p : codeptr) (root : Z) (lens : bool) : Prop :=
  1 <= root <= 15 /\ rep_on s p 0 root /\
  forall i, 0 <= i < 2 ^ root ->
    (leaf_ok_e lens (code_at s p i) /\ code_bits (code_at s p i) <= root)
    \/ (is_link (code_op (code_at s p i)) /\ code_bits (code_at s p i) = root
        /\ root + code_op (code_at s p i) <= 15
        /\ rep_on s p (code_val (code_at s p i)) (code_op (code_at s p i))
        /\ forall j, 0 <= j < 2 ^ code_op (code_at s p i) ->
             leaf_ok_e lens (code_at s p (code_val (code_at s p i) + j))
             /\ root + code_bits (code_at s p (code_val (code_at s p i) + j)) <= 15).

(**        's [lcons] (spec/zmodel/InflateInv.v, same body, so the two are convertible): the length of the code the
    slow DECODE reads from hold [h], the zero-padded hold of its current bits.  [ir_bits < lcons] (       's PEND at
    LEN) says the first DECODE must pull. *)
Definition s1_lcons (s : inflate_state) (h : Z) : Z :=
  let e := code_at s (is_lencode s) (Z.land h (Z.ones (is_lenbits s))) in
  if (1 <=? code_op e) && (code_op e <=? 15)
  then code_bits e + code_bits (code_at s (is_lencode s) (code_val e + Z.land (Z.shiftr h (code_bits e)) (zmask (code_op e))))
  else code_bits e.

(** ** The fast loop's environment against [s] *)

(** No window invariant is needed: the two machines compute the same window positions from the same fields; only
    [0 <= wnext] (the second window piece's start, [wrap32 (dist - written)] = wnext).  The bounds on [x] keep every
    [wrap32] of a count a no-op. *)
Definition XOK (x : ffx) (s : inflate_state) : Prop :=
  x_wsize x = is_wsize s /\ x_whave x = is_whave s /\ x_wnext x = is_wnext s /\ x_window x = is_window s
  /\ x_lmask x = zmask (is_lenbits s) /\ x_dmask x = zmask (is_distbits s) /\ x_sane x = is_sane s
  /\ 0 <= is_wnext s <= 32768
  /\ 0 <= x_beg x /\ x_end x + 257 < 2 ^ 64 /\ x_last x + 5 < rt_bud.

(** ** The relation at a symbol boundary *)

Record FRc (x : ffx) (s : inflate_state) (f : ffs) (v : iw) : Prop := mkFRc {
  fr_s : iclean (w_s v) = iclean s;
  fr_input : ic_input (w_c v) = x_input x;
  fr_ob : ic_outbuf (w_c v) = f_ob f;
  fr_put : ir_put (w_r v) = f_out f;
  fr_left : ir_left (w_r v) = x_end x + 257 - f_out f;
  fr_wrote : ir_out (w_r v) - ir_left (w_r v) = f_out f - x_beg x;
  fr_avail : ir_next (w_r v) + ir_have (w_r v) = x_last x + 5;
  fr_ahead : ir_next (w_r v) <= f_in f;
  fr_bits : f_bits f = ir_bits (w_r v) + 8 * (f_in f - ir_next (w_r v));
  fr_hold : f_hold f = ir_hold (w_r v) + sv (x_input x) (ir_next (w_r v)) (Z.to_nat (f_in f - ir_next (w_r v)))
                        * 2 ^ ir_bits (w_r v);
  fr_clean : 0 <= ir_hold (w_r v) < 2 ^ ir_bits (w_r v);
  fr_fbits : f_bits f < 64;
  fr_next0 : 0 <= ir_next (w_r v);
  fr_inb : f_in f <= x_last x + 5;
  fr_beg : x_beg x <= f_out f;
  fr_room : f_out f <= x_end x + 257
}.

(** A boundary inside LEN: the next symbol starts here. *)
Definition FR (x : ffx) (s : inflate_state) (f : ffs) (v : iw) : Prop :=
  is_mode (w_s v) = LEN /\ FRc x s f v.

(** Neither machine touches these during a symbol. *)
Definition SAME (v v' : iw) : Prop :=
  crest (w_c v') = crest (w_c v) /\ ir_in (w_r v') = ir_in (w_r v) /\ ir_out (w_r v') = ir_out (w_r v)
  /\ ir_ret (w_r v') = ir_ret (w_r v).

(** ** S1 *)

Definition S1_stmt : Prop :=
  forall fl x s f v,
    TabOK s (is_lencode s) (is_lenbits s) true -> TabOK s (is_distcode s) (is_distbits s) false ->
    XOK x s -> is_sane s <> 0 -> FR x s f v ->
    f_in f < x_last x -> f_out f < x_end x ->
    (forall i, ir_next (w_r v) <= i < x_last x + 5 -> 0 <= arr_get (x_input x) i < 256) ->
    (ir_bits (w_r v) < 8 \/ ir_bits (w_r v) < s1_lcons (w_s v) (ir_hold (w_r v))) ->
    match fast_trip x s f with
    | FCont f' => exists v', Steps ivar_slow fl v v' /\ FR x s f' v' /\ SAME v v' /\ ir_bits (w_r v') < 8
    | FBreak f' mode msg =>
        exists v', Steps ivar_slow fl v v' /\ is_mode (w_s v') = mode /\ FRc x s f' v' /\ SAME v v'
                   /\ ic_msg (w_c v') = match msg with Some m => m | None => ic_msg (w_c v) end
                   /\ ir_bits (w_r v') < 8
    end.

End RtBudS.
