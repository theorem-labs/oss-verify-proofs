(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.S1Pre — shared pieces for S1's main proof (            ,           )

    - [iclean] equalities give the table / window fields; [TabOK] moves along equal code arrays.
    - The fast pre-pull [fpull2_if] under the relation.
    - [FRc_of]: the relation at a boundary from the bit-stream relation and the bookkeeping. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Fast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Bits.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Copy.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Fwd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Slow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Arms.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma iclean_fields : forall s1 s2, iclean s1 = iclean s2 ->
  is_codes s1 = is_codes s2 /\ is_lencode s1 = is_lencode s2 /\ is_lenbits s1 = is_lenbits s2
  /\ is_distcode s1 = is_distcode s2 /\ is_distbits s1 = is_distbits s2 /\ is_window s1 = is_window s2
  /\ is_wsize s1 = is_wsize s2 /\ is_whave s1 = is_whave s2 /\ is_wnext s1 = is_wnext s2
  /\ is_sane s1 = is_sane s2.
Proof.
  intros s1 s2 H.
  exact (conj (f_equal is_codes H) (conj (f_equal is_lencode H) (conj (f_equal is_lenbits H)
        (conj (f_equal is_distcode H) (conj (f_equal is_distbits H) (conj (f_equal is_window H)
        (conj (f_equal is_wsize H) (conj (f_equal is_whave H) (conj (f_equal is_wnext H) (f_equal is_sane H)))))))))).
Qed.

Lemma iclean_back : forall s b, iclean (iset_back s b) = iclean s.
Proof. reflexivity. Qed.
Lemma iclean_length : forall s b, iclean (iset_length s b) = iclean s.
Proof. reflexivity. Qed.
Lemma iclean_mode : forall s b, iclean (iset_mode s b) = iclean s.
Proof. reflexivity. Qed.
Lemma iclean_extra : forall s b, iclean (iset_extra s b) = iclean s.
Proof. reflexivity. Qed.
Lemma iclean_offset : forall s b, iclean (iset_offset s b) = iclean s.
Proof. reflexivity. Qed.
Lemma iclean_was : forall s b, iclean (iset_was s b) = iclean s.
Proof. reflexivity. Qed.

Lemma code_at_codes : forall s1 s2 p i, is_codes s1 = is_codes s2 -> code_at s1 p i = code_at s2 p i.
Proof. intros s1 s2 [o| |] i H; unfold code_at; rewrite ?H; reflexivity. Qed.

Lemma TabOK_codes : forall s1 s2 p R lens, is_codes s1 = is_codes s2 -> TabOK s1 p R lens -> TabOK s2 p R lens.
Proof.
  intros s1 s2 p R lens E (Hr & Hrep & Hent). split; [exact Hr|]. split.
  - intros j j' Hj Hj' C. rewrite !(code_at_codes s2 s1) in * by congruence. exact (Hrep j j' Hj Hj' C).
  - intros i Hi. rewrite !(code_at_codes s2 s1) by congruence.
    destruct (Hent i Hi) as [L|(A & B & C & D & F)]; [left; exact L|right].
    split; [exact A|]. split; [exact B|]. split; [exact C|].
    split; [intros j j' Hj Hj' Cj; rewrite !(code_at_codes s2 s1) in * by congruence; exact (D j j' Hj Hj' Cj)|].
    intros j Hj. rewrite !(code_at_codes s2 s1) by congruence. exact (F j Hj).
Qed.

Lemma fdec_codes : forall s1 s2 p R f, is_codes s1 = is_codes s2 -> fdec s1 p R f = fdec s2 p R f.
Proof. intros s1 s2 p R f E. unfold fdec. rewrite !(code_at_codes s1 s2) by exact E. reflexivity. Qed.

(** The two link tests agree with the table classes. *)
Lemma TL_iff : forall s p R i, TabOK s p R true -> 0 <= i < 2 ^ R ->
  TL (code_at s p i) = true <-> is_link (code_op (code_at s p i)).
Proof.
  intros s p R i (Hr & _ & Hent) Hi. pose proof (code_op_range (code_at s p i)) as Ro. unfold TL.
  destruct (Hent i Hi) as [[[Lf _] _]|(Lk & _)].
  - split; [|intros C; unfold is_link in C; exfalso; cbv beta iota in Lf;
                destruct Lf as [[L|L]|[_ L]]; [lia|lia|destruct (link_bits _ C) as (_ & B & _); contradiction]].
    intros T. apply andb_true_iff in T. destruct T as [T1 T2]. rewrite negb_true_iff, Z.eqb_neq in T1.
    rewrite Z.eqb_eq in T2. exfalso. cbv beta iota in Lf. destruct Lf as [[L|L]|[L16 L64]]; [lia| |].
    + destruct (base_bits (code_op (code_at s p i)) ltac:(lia)) as (_ & _ & _ & B & _). contradiction.
    + destruct (inv_bits _ Ro L16 L64) as [_ B]. contradiction.
  - split; [intros _; exact Lk|]. intros _. unfold is_link in Lk. destruct (link_bits _ Lk) as (_ & _ & B & _).
    apply andb_true_iff. split; [apply negb_true_iff, Z.eqb_neq; lia | apply Z.eqb_eq; exact B].
Qed.

Lemma TD_iff : forall s p R i, TabOK s p R false -> 0 <= i < 2 ^ R ->
  TD (code_at s p i) = true <-> is_link (code_op (code_at s p i)).
Proof.
  intros s p R i (Hr & _ & Hent) Hi. pose proof (code_op_range (code_at s p i)) as Ro. unfold TD.
  destruct (Hent i Hi) as [[[Lf _] _]|(Lk & _)].
  - split; [|intros C; unfold is_link in C; exfalso; cbv beta iota in Lf;
                destruct Lf as [L|[_ L]]; [lia|destruct (link_bits _ C) as (_ & B & _); contradiction]].
    intros T. rewrite Z.eqb_eq in T. exfalso. cbv beta iota in Lf. destruct Lf as [L|[L16 L64]].
    + destruct (base_bits (code_op (code_at s p i)) ltac:(lia)) as (_ & _ & _ & B & _). contradiction.
    + destruct (inv_bits _ Ro L16 L64) as [_ B]. contradiction.
  - split; [intros _; exact Lk|]. intros _. unfold is_link in Lk. destruct (link_bits _ Lk) as (_ & _ & B & _).
    apply Z.eqb_eq. exact B.
Qed.

(** ** The fast pre-pull *)

Lemma fpull_fields : forall x f, f_out (fpull x f) = f_out f /\ f_ob (fpull x f) = f_ob f /\ f_len (fpull x f) = f_len f
  /\ f_dist (fpull x f) = f_dist f /\ f_op (fpull x f) = f_op f /\ f_from (fpull x f) = f_from f
  /\ f_in (fpull x f) = f_in f + 1 /\ f_bits (fpull x f) = wrap32 (f_bits f + 8).
Proof. intros x f. repeat split. Qed.

Lemma fpull2_ok : forall x f r, BS (x_input x) f r -> f_bits f < 64 ->
  (f_bits f < 15 -> Bytes (x_input x) (ir_next r) (f_in f + 2)) ->
  BS (x_input x) (fpull2_if x f) r /\ 15 <= f_bits (fpull2_if x f) /\ f_bits (fpull2_if x f) < 64
  /\ ((f_bits f < 15 /\ f_in (fpull2_if x f) = f_in f + 2 /\ f_bits (fpull2_if x f) = f_bits f + 16)
      \/ (15 <= f_bits f /\ fpull2_if x f = f))
  /\ f_out (fpull2_if x f) = f_out f /\ f_ob (fpull2_if x f) = f_ob f /\ f_len (fpull2_if x f) = f_len f
  /\ f_dist (fpull2_if x f) = f_dist f.
Proof.
  intros x f r Hbs H64 Hby. pose proof (bs_bits_nonneg _ _ _ Hbs) as B0. pose proof (bs_bits _ _ _ Hbs) as Bi.
  pose proof (bs_ahead _ _ _ Hbs) as Ah.
  unfold fpull2_if. destruct (Z.ltb_spec (f_bits f) 15) as [Lt|Ge].
  - specialize (Hby Lt).
    assert (B1 : BS (x_input x) (fpull x f) r)
      by (apply BS_fpull; [exact Hbs | apply (Bytes_sub _ _ _ _ _ Hby); lia | lia]).
    destruct (fpull_fields x f) as (O1 & Ob1 & L1 & D1 & P1 & Fr1 & I1 & Bt1).
    rewrite ?wrap32_id in Bt1 by lia.
    assert (B2 : BS (x_input x) (fpull x (fpull x f)) r)
      by (apply BS_fpull; [exact B1 | apply (Bytes_sub _ _ _ _ _ Hby); lia | lia]).
    destruct (fpull_fields x (fpull x f)) as (O2 & Ob2 & L2 & D2 & P2 & Fr2 & I2 & Bt2).
    rewrite ?wrap32_id in Bt2 by lia.
    split; [exact B2|]. split; [lia|]. split; [lia|]. split; [left; split; [exact Lt | split; lia]|].
    split; [congruence|]. split; [congruence|]. split; [congruence | congruence].
  - split; [exact Hbs|]. split; [lia|]. split; [lia|]. split; [right; split; [exact Ge | reflexivity]|].
    repeat split.
Qed.

(** ** The relation at a boundary, from its parts *)

Lemma FRc_of : forall x s f v,
  BS (x_input x) f (w_r v) -> iclean (w_s v) = iclean s -> ic_input (w_c v) = x_input x -> ic_outbuf (w_c v) = f_ob f ->
  ir_put (w_r v) = f_out f -> ir_left (w_r v) = x_end x + 257 - f_out f ->
  ir_out (w_r v) - ir_left (w_r v) = f_out f - x_beg x -> Avail (x_last x + 5) (w_r v) ->
  f_bits f < 64 -> f_in f <= x_last x + 5 -> x_beg x <= f_out f <= x_end x + 257 -> FRc x s f v.
Proof.
  intros x s f v Hbs Hs Hi Ho Hp Hl Hw [Av A0] H64 Hin Hb.
  destruct Hbs as [A Bi Ho2 C]. constructor; try assumption; lia.
Qed.

End RtBudS.
