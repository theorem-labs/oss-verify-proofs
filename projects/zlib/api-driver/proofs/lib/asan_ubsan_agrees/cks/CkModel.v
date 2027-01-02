(* [comment removed for export]





















 *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* ========================================================================= *)
(** ** Constants                                                             *)
(* ========================================================================= *)

Definition M32  : Z := 4294967295.        (* 0xffffffff *)
Definition POLY : Z := 3988292384.        (* 0xedb88320, p(x) reflected, x^32 implied *)
Definition X0   : Z := 2147483648.        (*            = 2^31, the polynomial 1 = x^0 *)
Definition BASE : Z := 65521.             (* largest prime below 2^16 *)
Definition NMAX : Z := 5552.              (* NMAX of adler32.c; NMAX / 16 = 347 *)

Definition Zlen {A} (l : list A) : Z := Z.of_nat (length l).

(* ========================================================================= *)
(** ** multmodp  (crc32.c lines 146-161)                                     *)
(* ========================================================================= *)

(** [b = b & 1 ? (b >> 1) ^ POLY : b >> 1] — multiply by x, reflected *)
Definition bstep (b : Z) : Z :=
  if Z.odd b then Z.lxor (Z.shiftr b 1) POLY else Z.shiftr b 1.

(** The [for (;;)] loop seen from its head with [m = 2^i]:
      if (a & m) { p ^= b; if ((a & (m - 1)) == 0) break; }
      m >>= 1; b = bstep b;
    [a & m <> 0] is [Z.testbit a i]; [a & (m-1)] is [a mod 2^i] (for [0 <= a]).
    At [i = 0] the C loop either breaks (bit 0 of [a] set) or runs forever
    with [m = 0]; the model just returns [p] in the latter (unreachable) case.
    Precondition used everywhere: [a mod 2^32 <> 0]. *)
Fixpoint mm_loop (i : nat) (a b p : Z) : Z :=
  let hit := Z.testbit a (Z.of_nat i) in
  let p' := if hit then Z.lxor p b else p in
  if hit && (a mod 2 ^ (Z.of_nat i) =? 0) then p'
  else match i with
       | O => p'
       | S i' => mm_loop i' a (bstep b) p'
       end.

Definition multmodp (a b : Z) : Z := mm_loop 31 a b 0.

(* ========================================================================= *)
(** ** x2nmodp  (crc32.c lines 167-178), x2n_table accessor [x2n] in CkTables *)
(* ========================================================================= *)

(** [p = 1<<31; while (n) { if (n & 1) p = multmodp(x2n_table[k & 31], p); n >>= 1; k++; }]
    [n] is a signed 64-bit value; [n >> 1] is arithmetic = [Z.shiftr].  For
    [0 <= n < 2^64] at most 64 iterations happen, hence fuel 64. *)
Fixpoint x2n_loop (fuel : nat) (n k p : Z) : Z :=
  match fuel with
  | O => p
  | S f =>
      if n =? 0 then p
      else x2n_loop f (Z.shiftr n 1) (k + 1)
             (if Z.odd n then multmodp (x2n (k mod 32)) p else p)
  end.

Definition x2nmodp (n k : Z) : Z := x2n_loop 64 n k X0.

(** unfolding equations in the shape of the machine loop *)
Lemma x2n_loop_done : forall f k p, x2n_loop f 0 k p = p.
Proof. intros [|f] k p; reflexivity. Qed.

Lemma x2n_loop_step : forall f n k p, n <> 0 ->
  x2n_loop (S f) n k p
  = x2n_loop f (Z.shiftr n 1) (k + 1) (if Z.odd n then multmodp (x2n (k mod 32)) p else p).
Proof. intros f n k p Hn. cbn [x2n_loop]. destruct (Z.eqb_spec n 0); [lia|reflexivity]. Qed.

(* ========================================================================= *)
(** ** crc32_combine*, crc32_combine_gen*, crc32_combine_op (crc32.c l.1019-1049) *)
(* ========================================================================= *)

(** [multmodp]'s C arguments are [z_crc_t] (uint32): the callers' 64-bit
    values are truncated.  [multmodp a b] only inspects bits 0..31 of [a], so no
    truncation is written on [a]; on [b] the models below are stated for
    [0 <= crc1 < 2^32] (always the case in the harness: every crc passed is a
    [crc32_z] result or has been masked with [M32]).  *)
(* zlib 1.4 (                       ,        's 1.4 checksum edition fr-t3-15r cks/CkModel         , by
                            ; crc32.c 1.4 l.954-982): crc32_combine_gen64 returns 0 for a negative length;
   crc32_combine_op returns 0 for op = 0 and masks crc1 to 32 bits (multmodp now takes uLong); crc32_combine64 is
   crc32_combine_op at crc32_combine_gen64. 1.3.1's three bodies are the else branches. *)
Definition crc32_combine_gen64 (len2 : Z) : Z := if len2 <? 0 then 0 else x2nmodp len2 3.
Definition crc32_combine_gen (len2 : Z) : Z := crc32_combine_gen64 len2.
Definition crc32_combine_op (crc1 crc2 op : Z) : Z :=
  if op =? 0 then 0 else Z.lxor (multmodp op (Z.land crc1 M32)) (Z.land crc2 M32).
Definition crc32_combine64 (crc1 crc2 len2 : Z) : Z := crc32_combine_op crc1 crc2 (crc32_combine_gen64 len2).
Definition crc32_combine (crc1 crc2 len2 : Z) : Z := crc32_combine64 crc1 crc2 len2.

(* ========================================================================= *)
(** ** crc32_z  (crc32.c lines 690-1010, the [#else] of ARMCRC32, W = 4, N = 5) *)
(* ========================================================================= *)

(** one byte: [crc = (crc >> 8) ^ crc_table[(crc ^ *buf++) & 0xff]]
    (the asm computes [byte ^ crc], hence the operand order inside [Z.land]) *)
Definition crc_byte (c b : Z) : Z :=
  Z.lxor (Z.shiftr c 8) (ctab (Z.land (Z.lxor b c) 255)).

Definition crc_bytes (c : Z) (bs : list Z) : Z := fold_left crc_byte bs c.

Lemma crc_bytes_nil : forall c, crc_bytes c [] = c.
Proof. reflexivity. Qed.
Lemma crc_bytes_cons : forall c b bs, crc_bytes c (b :: bs) = crc_bytes (crc_byte c b) bs.
Proof. reflexivity. Qed.
Lemma crc_bytes_app : forall c bs1 bs2, crc_bytes c (bs1 ++ bs2) = crc_bytes (crc_bytes c bs1) bs2.
Proof. intros. unfold crc_bytes. apply fold_left_app. Qed.

(** [crc_word]: [W = 4] times [data = (data >> 8) ^ crc_table[data & 0xff]] *)
Definition crc_word1 (x : Z) : Z := Z.lxor (Z.shiftr x 8) (ctab (Z.land x 255)).
Definition crc_word (x : Z) : Z := crc_word1 (crc_word1 (crc_word1 (crc_word1 x))).

(** little-endian 32-bit word of four bytes, and the words of a byte list *)
Definition wle (b0 b1 b2 b3 : Z) : Z := b0 + 2 ^ 8 * b1 + 2 ^ 16 * b2 + 2 ^ 24 * b3.

Fixpoint words_le (bs : list Z) : list Z :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: rest => wle b0 b1 b2 b3 :: words_le rest
  | _ => []
  end.

(** one lane, one block: [w = crc_k ^ word_k];
    [crc_k = B0[w & 0xff] ^ B1[(w >> 8) & 0xff] ^ B2[(w >> 16) & 0xff] ^ B3[(w >> 24) & 0xff]]
    (C evaluation order: ((B0 ^ B1) ^ B2) ^ B3) *)
Definition braid1 (c w : Z) : Z :=
  let x := Z.lxor c w in
  Z.lxor (Z.lxor (Z.lxor (btab 0 (Z.land x 255))
                         (btab 1 (Z.land (Z.shiftr x 8) 255)))
                 (btab 2 (Z.land (Z.shiftr x 16) 255)))
         (btab 3 (Z.land (Z.shiftr x 24) 255)).

(** the five lanes over one 20-byte block ([cs] = the five lane crcs) *)
Definition braid_step (cs : list Z) (blk : list Z) : list Z :=
  map (fun cw => braid1 (fst cw) (snd cw)) (combine cs (words_le blk)).

(** consecutive 20-byte blocks of a byte list *)
Definition block (i : nat) (bs : list Z) : list Z := firstn 20 (skipn (20 * i) bs).

Fixpoint blocks_of (n : nat) (bs : list Z) : list (list Z) :=
  match n with
  | O => []
  | S n' => firstn 20 bs :: blocks_of n' (skipn 20 bs)
  end.

(** the [while (      )] loop: lane states after the given blocks *)
Fixpoint braid_run (cs : list Z) (blocks : list (list Z)) : list Z :=
  match blocks with
  | [] => cs
  | blk :: rest => braid_run (braid_step cs blk) rest
  end.

(** lane states after the first [i] blocks of [bs] — the main-loop head state *)
Definition braid_state (cs : list Z) (i : nat) (bs : list Z) : list Z :=
  braid_run cs (blocks_of i bs).

(** the last block: [crc = crc_word(crc0 ^ words[0]); crc = crc_word(crc1 ^ words[1] ^ crc); ...] *)
Definition braid_last (cs : list Z) (blk : list Z) : Z :=
  match cs, words_le blk with
  | [c0; c1; c2; c3; c4], [w0; w1; w2; w3; w4] =>
      let r := crc_word (Z.lxor c0 w0) in
      let r := crc_word (Z.lxor (Z.lxor c1 w1) r) in
      let r := crc_word (Z.lxor (Z.lxor c2 w2) r) in
      let r := crc_word (Z.lxor (Z.lxor c3 w3) r) in
      crc_word (Z.lxor (Z.lxor c4 w4) r)
  | _, _ => 0
  end.

(** number of bytes done singly to reach a 4-byte boundary from address [adr] *)
Definition align4 (adr : Z) : Z := (4 - adr mod 4) mod 4.

(** The braided section (entered iff [len >= N*W + W - 1 = 23]) from the
    pre-conditioned crc [c]: returns the crc after the last block and the
    remaining bytes. *)
Definition crc_braid_phase (adr c : Z) (bs : list Z) : Z * list Z :=
  let na := align4 adr in
  let c1 := crc_bytes c (firstn (Z.to_nat na) bs) in
  let bs1 := skipn (Z.to_nat na) bs in
  let blks := Zlen bs1 / 20 in
  let cs := braid_state [c1; 0; 0; 0; 0] (Z.to_nat (blks - 1)) bs1 in
  let c2 := braid_last cs (block (Z.to_nat (blks - 1)) bs1) in
  (c2, skipn (Z.to_nat (20 * blks)) bs1).

(** [crc32_z(crc, buf, len)] for [buf <> NULL] at address [adr], [bs] = the
    [len] bytes at [buf].  ([crc32_z(_, NULL, _) = 0].)
    Pre-conditioning [(~crc) & 0xffffffff]; braided section iff [len >= 23];
    then the [while (len >= 8)] (8 x unrolled) and [while (len)] loops, which
    together are one [crc_bytes] over the remaining bytes; post-conditioning. *)
Definition crc_pre (c : Z) : Z := Z.land (Z.lnot c) M32.

Definition crc32_z_model (adr c : Z) (bs : list Z) : Z :=
  let c0 := crc_pre c in
  let cr := if Zlen bs <? 23 then (c0, bs) else crc_braid_phase adr c0 bs in
  Z.lxor (crc_bytes (fst cr) (snd cr)) M32.

(** [crc32(crc, buf, len)] = [crc32_z(crc, buf, (z_size_t)(uInt)len)]: identical
    model once the caller has truncated [len] to 32 bits. *)
Definition crc32_model := crc32_z_model.

(* ========================================================================= *)
(** ** adler32_z  (adler32.c lines 63-128)                                   *)
(* ========================================================================= *)

Definition lo16 (a : Z) : Z := Z.land a 65535.                 (* adler & 0xffff *)
Definition hi16 (a : Z) : Z := Z.land (Z.shiftr a 16) 65535.   (* (adler >> 16) & 0xffff *)

(** [if (x >= BASE) x -= BASE] *)
Definition csub (x : Z) : Z := if BASE <=? x then x - BASE else x.

(** the plain running sums [adler += *buf++; sum2 += adler] (no reduction);
    DO16 / DO8 / the byte loops are all this fold *)
Fixpoint adler_fold (ab : Z * Z) (bs : list Z) : Z * Z :=
  match bs with
  | [] => ab
  | x :: r => let a := fst ab + x in adler_fold (a, snd ab + a) r
  end.

Lemma adler_fold_nil : forall ab, adler_fold ab [] = ab.
Proof. reflexivity. Qed.
Lemma adler_fold_cons : forall a b x r,
  adler_fold (a, b) (x :: r) = adler_fold (a + x, b + (a + x)) r.
Proof. reflexivity. Qed.
Lemma adler_fold_app : forall ab bs1 bs2,
  adler_fold ab (bs1 ++ bs2) = adler_fold (adler_fold ab bs1) bs2.
Proof.
  intros ab bs1; revert ab; induction bs1 as [|x r IH]; intros ab bs2; [reflexivity|].
  cbn [adler_fold app]. apply IH.
Qed.

(** [return adler | (sum2 << 16)] *)
Definition adler_comb (a b : Z) : Z := Z.lor a (Z.shiftl b 16).

(** the [while (len >= NMAX)] loop: [n] blocks of 5552 bytes, both sums reduced
    ([%= BASE]) at the end of each block *)
Fixpoint adler_blocks (n : nat) (ab : Z * Z) (bs : list Z) : Z * Z :=
  match n with
  | O => ab
  | S n' =>
      let ab1 := adler_fold ab (firstn (Z.to_nat NMAX) bs) in
      adler_blocks n' (fst ab1 mod BASE, snd ab1 mod BASE) (skipn (Z.to_nat NMAX) bs)
  end.

(** [adler32_z(adler, buf, len)] for [buf <> NULL], [bs] = the [len] bytes.
    ([adler32_z(_, NULL, len) = 1] when [len <> 1].)
      len == 1 : two single conditional subtracts (NOT full reductions);
      len < 16 : plain fold, then ONE conditional subtract on [adler] and
                 [sum2 %= BASE];
      else     : [len / NMAX] blocks with both sums reduced after each, then,
                 if bytes remain, plain fold ([while (len >= 16)] DO16 groups +
                 [while (len--)]) and both sums reduced. *)
Definition adler32_z_model (adler : Z) (bs : list Z) : Z :=
  let a := lo16 adler in
  let b := hi16 adler in
  let len := Zlen bs in
  if len =? 1 then
    let a1 := csub (a + hd 0 bs) in
    let b1 := csub (b + a1) in
    adler_comb a1 b1
  else if len <? 16 then
    let ab := adler_fold (a, b) bs in
    adler_comb (csub (fst ab)) (snd ab mod BASE)
  else
    let nblk := len / NMAX in
    let ab1 := adler_blocks (Z.to_nat nblk) (a, b) bs in
    let rest := skipn (Z.to_nat (NMAX * nblk)) bs in
    match rest with
    | [] => adler_comb (fst ab1) (snd ab1)
    | _ => let ab2 := adler_fold ab1 rest in
           adler_comb (fst ab2 mod BASE) (snd ab2 mod BASE)
    end.

(** [adler32(adler, buf, len)] = [adler32_z] after the caller's 32-bit truncation of [len] *)
Definition adler32_model := adler32_z_model.

(* ========================================================================= *)
(** ** adler32_combine_ / adler32_combine / adler32_combine64 (adler32.c l.136-164) *)
(* ========================================================================= *)

(** [len2] is signed 64-bit; for [len2 < 0] the function returns [0xffffffff].
    [MOD63(len2)] is [len2 %= BASE]; [rem = (unsigned)len2]; [rem * sum1] is a
    64-bit product (< 65521 * 65536). *)
Definition adler32_combine_model (adler1 adler2 len2 : Z) : Z :=
  if len2 <? 0 then M32
  else
    let rem := len2 mod BASE in
    let sum1 := Z.land adler1 65535 in
    let sum2 := (rem * sum1) mod BASE in
    let sum1 := sum1 + (Z.land adler2 65535 + BASE - 1) in
    let sum2 := sum2 + (Z.land (Z.shiftr adler1 16) 65535
                        + Z.land (Z.shiftr adler2 16) 65535 + BASE - rem) in
    let sum1 := csub sum1 in
    let sum1 := csub sum1 in
    let sum2 := if 2 * BASE <=? sum2 then sum2 - 2 * BASE else sum2 in
    let sum2 := csub sum2 in
    adler_comb sum1 sum2.
