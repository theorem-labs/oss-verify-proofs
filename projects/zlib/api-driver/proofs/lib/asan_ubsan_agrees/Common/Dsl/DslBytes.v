(* [comment removed for export]































 *)

From Stdlib Require Import ZArith NArith List Bool.
From Stdlib Require Import Strings.String Strings.Ascii.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(** ** Bytes and machine-width wrapping                                       *)
(* ------------------------------------------------------------------------- *)

Definition byte := Z.

Definition two8  : Z := 256.
Definition two16 : Z := 65536.
Definition two32 : Z := 4294967296.
Definition two64 : Z := 18446744073709551616.

(** [x mod 2^k], COMPUTED as a bitwise AND with [2^k - 1] ([Z.land] is
    linear in the bit length under [vm_compute]; [Z.modulo] is a long
    division, ~10x slower on 64-bit operands, and the digest folds every
    output byte).  [m64_mod] etc. below restate each as the [mod] it
    means, for proofs. *)
Definition ones8  : Z := 255.
Definition ones32 : Z := 4294967295.
Definition ones64 : Z := 18446744073709551615.
Definition m8  (x : Z) : Z := Z.land x ones8.
Definition m32 (x : Z) : Z := Z.land x ones32.
Definition m64 (x : Z) : Z := Z.land x ones64.

Lemma m8_mod x : m8 x = x mod two8.
Proof. unfold m8, ones8. change 255 with (Z.ones 8). rewrite Z.land_ones by (compute; discriminate). reflexivity. Qed.
Lemma m32_mod x : m32 x = x mod two32.
Proof. unfold m32, ones32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by (compute; discriminate). reflexivity. Qed.
Lemma m64_mod x : m64 x = x mod two64.
Proof. unfold m64, ones64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by (compute; discriminate). reflexivity. Qed.

(** C [x >> k] and [x << k] on a [uint64_t]. *)
Definition shr64 (x : Z) (k : Z) : Z := Z.shiftr x k.
Definition shl64 (x : Z) (k : Z) : Z := m64 (Z.shiftl x k).

(* ------------------------------------------------------------------------- *)
(** ** FNV-1a 64 (dsl_fold, dsl_report, dsl_ser)                              *)
(* ------------------------------------------------------------------------- *)

(** NB: dsl.h spells the basis 1469598103934665603 (19 digits), NOT the
    standard FNV-64 offset basis 14695981039346656037; the model follows
    dsl.h, since that is what the binaries compute. *)
Definition fnv_basis : Z := 1469598103934665603.
Definition fnv_prime : Z := 1099511628211.

(** One byte: [h ^= b; h *= prime] in [uint64_t].  The product is
    written [fnv_prime * _]: [Pos.mul] recurses over its FIRST argument's
    bits and adds only at set bits, and the FNV prime 0x100000001B3 has 7
    of them -- measured ~10x faster under [vm_compute] than [_ * fnv_prime]
    combined with a [mod].  [fnv_step_spec] is the textbook form. *)
Definition fnv_step (h : Z) (b : byte) : Z := m64 (fnv_prime * Z.lxor h b).

Lemma fnv_step_spec h b : fnv_step h b = (Z.lxor h b * fnv_prime) mod two64.
Proof. unfold fnv_step. rewrite m64_mod, Z.mul_comm. reflexivity. Qed.

Definition fnv_fold (h : Z) (l : list byte) : Z := fold_left fnv_step l h.

Definition fnv64 (l : list byte) : Z := fnv_fold fnv_basis l.

(* ------------------------------------------------------------------------- *)
(** ** Little-endian composition                                              *)
(* ------------------------------------------------------------------------- *)

(** [k] little-endian bytes of [v] (low byte first); [v] is first reduced
    modulo [256^k] by construction. *)
Fixpoint le_bytes (k : nat) (v : Z) : list byte :=
  match k with
  | O => []
  | S k' => (v mod 256) :: le_bytes k' (v / 256)
  end.

(** Value of a little-endian byte list. *)
Fixpoint le_value (l : list byte) : Z :=
  match l with
  | [] => 0
  | b :: t => b + 256 * le_value t
  end.

(* ------------------------------------------------------------------------- *)
(** ** printf fragments                                                       *)
(* ------------------------------------------------------------------------- *)

(** Digits of [v > 0], most significant first; [[]] for [v = 0]
    (= Common.Decimal.udigits_aux). *)
Fixpoint udigits_aux (v : Z) (fuel : nat) : list Z :=
  match fuel with
  | O => []
  | S f => if v =? 0 then []
           else udigits_aux (v / 10) f ++ [48 + v mod 10]
  end.

Definition dec_fuel : nat := 24%nat.

(** "%u" / "%lu" / "%llu" of a non-negative value (= Common.Decimal.udecZ). *)
Definition udecZ (v : Z) : list Z :=
  if v =? 0 then [48] else udigits_aux v dec_fuel.

(** "%d" / "%lld" (= Common.Decimal.sdecZ). *)
Definition sdecZ (v : Z) : list Z :=
  if v <? 0 then 45 :: udecZ (- v) else udecZ v.

Definition udecN (n : N) : list Z := udecZ (Z.of_N n).

(** One lowercase hex digit. *)
Definition hexdigit (d : Z) : Z := if d <? 10 then 48 + d else 87 + d.

(** "%016llx": exactly 16 lowercase hex digits of [v mod 2^64], most
    significant first (nibbles by mask and shift; [hex_aux_spec] is the
    div/mod reading). *)
Fixpoint hex_aux (k : nat) (v : Z) (acc : list Z) : list Z :=
  match k with
  | O => acc
  | S k' => hex_aux k' (Z.shiftr v 4) (hexdigit (Z.land v 15) :: acc)
  end.

Lemma hex_aux_step k v acc :
  hex_aux (S k) v acc = hex_aux k (v / 16) (hexdigit (v mod 16) :: acc).
Proof.
  cbn [hex_aux]. rewrite Z.shiftr_div_pow2 by discriminate.
  change 15 with (Z.ones 4). rewrite Z.land_ones by discriminate. reflexivity.
Qed.

Definition hex16 (v : Z) : list Z := hex_aux 16 (m64 v) [].

(** A string literal as byte values.  Used only on closed literals, so
    every use site computes at definition time. *)
Fixpoint s (str : string) : list Z :=
  match str with
  | EmptyString => []
  | String c rest => Z.of_N (N_of_ascii c) :: s rest
  end.

(* ------------------------------------------------------------------------- *)
(** ** N-counted list operations                                              *)
(* ------------------------------------------------------------------------- *)

Fixpoint lengthN {A} (l : list A) : N :=
  match l with
  | [] => 0%N
  | _ :: t => N.succ (lengthN t)
  end.

(** [lsplitN n l = (firstn n l, skipn n l)], CLAMPED: if [l] is shorter
    than [n] the first component is all of [l].  This clamp IS dsl.h's
    "a frame that would extend past the program's end is clamped to it"
    and dsl_take's "clamps its slice to the frame's remainder". *)
Fixpoint lsplitN {A} (n : N) (l : list A) : list A * list A :=
  match l with
  | [] => ([], [])
  | x :: t => if (n =? 0)%N then ([], l)
              else let '(a, b) := lsplitN (N.pred n) t in (x :: a, b)
  end.

Definition ltakeN {A} (n : N) (l : list A) : list A := fst (lsplitN n l).
Definition ldropN {A} (n : N) (l : list A) : list A := snd (lsplitN n l).

Fixpoint nthN {A} (n : N) (l : list A) (d : A) : A :=
  match l with
  | [] => d
  | x :: t => if (n =? 0)%N then x else nthN (N.pred n) t d
  end.

(** Replace element [n] (no-op past the end). *)
Fixpoint set_nthN {A} (n : N) (l : list A) (v : A) : list A :=
  match l with
  | [] => []
  | x :: t => if (n =? 0)%N then v :: t else x :: set_nthN (N.pred n) t v
  end.

Fixpoint repeatN_aux {A} (k : nat) (v : A) (acc : list A) : list A :=
  match k with O => acc | S k' => repeatN_aux k' v (v :: acc) end.
Definition repeatN {A} (n : N) (v : A) : list A := repeatN_aux (N.to_nat n) v [].

(** Flatten a REVERSED list of chunks (the output accumulators keep the
    most recent chunk first). *)
Definition concat_rev (chunks : list (list byte)) : list byte :=
  fold_left (fun acc c => c ++ acc) chunks [].

(* ------------------------------------------------------------------------- *)
(** ** Sanity examples (closed, checked at compile time)                      *)
(* ------------------------------------------------------------------------- *)

Example hex16_ex : hex16 1469598103934665603 = s "14650fb0739d0383".
Proof. vm_compute. reflexivity. Qed.
Example udecZ_ex : udecZ 4096 = s "4096". Proof. reflexivity. Qed.
Example sdecZ_ex : sdecZ (-12) = s "-12". Proof. reflexivity. Qed.
Example fnv_ex : hex16 (fnv64 (s "a")) = s "44bd8ad473cd9906".
Proof. vm_compute. reflexivity. Qed.
Example lsplitN_ex : lsplitN 2 [1;2;3] = ([1;2],[3]) /\ lsplitN 5 [1;2;3] = ([1;2;3],[]).
Proof. split; reflexivity. Qed.
Example le_ex : le_bytes 4 0x01020304 = [4;3;2;1] /\ le_value [4;3;2;1] = 0x01020304.
Proof. split; reflexivity. Qed.
