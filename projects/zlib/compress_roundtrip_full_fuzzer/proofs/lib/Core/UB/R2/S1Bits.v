(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.S1Bits — the bit-stream relation between the fast reader and the slow one, and the slow primitives under it
    (            ,           ; S1 of Z1)

    [BS inp f r]: the fast reader [f] is the slow one [r] plus the whole bytes it pulled ahead (S1Fast's fr_* bit
    fields).  Pulls on either side, drops of bits the slow side has, and the slow DECODE / NEEDBITS loops keep it.
    [DEC]: the slow DECODE returns the entry the fast lookup reads, whenever the table is replicated. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZMore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.S1Fast.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
(* [lia] need not look for quotients in this file. *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition Bytes (inp : arr) (lo hi : Z) : Prop := forall i, lo <= i < hi -> 0 <= arr_get inp i < 256.

Lemma Bytes_sub : forall inp lo hi lo' hi', Bytes inp lo hi -> lo <= lo' -> hi' <= hi -> Bytes inp lo' hi'.
Proof. intros inp lo hi lo' hi' B L H i Hi. apply B. lia. Qed.

Lemma sv_S : forall inp i n, sv inp i (S n) = arr_get inp i + 256 * sv inp (i + 1) n.
Proof. reflexivity. Qed.

Lemma sv_range : forall inp n i, Bytes inp i (i + Z.of_nat n) -> 0 <= sv inp i n < 2 ^ (8 * Z.of_nat n).
Proof.
  intros inp n. induction n as [|n IH]; intros i H.
  - cbn. lia.
  - rewrite sv_S. assert (Hb := H i ltac:(lia)).
    assert (IH' := IH (i + 1) ltac:(intros j Hj; apply H; lia)).
    replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia.
    rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. nia.
Qed.

Lemma sv_last : forall inp n i,
  sv inp i (S n) = sv inp i n + arr_get inp (i + Z.of_nat n) * 2 ^ (8 * Z.of_nat n).
Proof.
  intros inp n. induction n as [|n IH]; intros i.
  - replace (i + Z.of_nat 0) with i by lia. replace (8 * Z.of_nat 0) with 0 by lia.
    cbn [sv]. change (2 ^ 0) with 1. lia.
  - rewrite (sv_S inp i (S n)), (sv_S inp i n), (IH (i + 1)).
    replace (i + 1 + Z.of_nat n) with (i + Z.of_nat (S n)) by lia.
    replace (8 * Z.of_nat (S n)) with (8 * Z.of_nat n + 8) by lia.
    rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. ring.
Qed.

(** ** Powers of two, masks *)

Lemma pow2_pos : forall n, 0 <= n -> 0 < 2 ^ n.
Proof. intros n H. apply Z.pow_pos_nonneg; lia. Qed.

Lemma mod_div_pow2 : forall h d m, 0 <= d -> 0 <= m -> (h mod 2 ^ (d + m)) / 2 ^ d = (h / 2 ^ d) mod 2 ^ m.
Proof.
  intros h d m Hd Hm. apply Z.bits_inj'. intros n Hn.
  rewrite Z.div_pow2_bits by lia.
  destruct (Z_lt_le_dec n m) as [L|L].
  - rewrite Z.mod_pow2_bits_low by lia. rewrite Z.mod_pow2_bits_low by lia.
    rewrite Z.div_pow2_bits by lia. reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma mod_mod_pow2 : forall a m c, 0 <= c <= m -> (a mod 2 ^ m) mod 2 ^ c = a mod 2 ^ c.
Proof.
  intros a m c H. apply Z.bits_inj'. intros n Hn.
  destruct (Z_lt_le_dec n c) as [L|L].
  - rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite (Z.mod_pow2_bits_high (a mod 2 ^ m)) by lia. rewrite (Z.mod_pow2_bits_high a) by lia. reflexivity.
Qed.

Lemma zmask_ones : forall n, 0 <= n <= 32 -> zmask n = Z.ones n.
Proof.
  intros n H. unfold zmask. rewrite Z.shiftl_1_l, ?wrap32_id; [rewrite Z.ones_equiv; lia|].
  assert (2 ^ n <= 2 ^ 32) by (apply Z.pow_le_mono_r; lia). pose proof (pow2_pos n ltac:(lia)). lia.
Qed.

Lemma land_zmask : forall a n, 0 <= n <= 32 -> Z.land a (zmask n) = a mod 2 ^ n.
Proof. intros a n H. rewrite zmask_ones by exact H. apply Z.land_ones. lia. Qed.

Lemma wrap32_mod_pow2 : forall a n, 0 <= n <= 32 -> (wrap32 a) mod 2 ^ n = a mod 2 ^ n.
Proof. intros a n H. rewrite wrap32_mod. apply mod_mod_pow2. lia. Qed.

Lemma BITSv_mod : forall h n, 0 <= n <= 32 -> BITSv h n = h mod 2 ^ n.
Proof. intros h n H. unfold BITSv. rewrite land_zmask by exact H. apply wrap32_mod_pow2. exact H. Qed.

Lemma land_wrap32_zmask : forall a n, 0 <= n <= 32 -> Z.land (wrap32 a) (zmask n) = a mod 2 ^ n.
Proof. intros a n H. rewrite land_zmask by exact H. apply wrap32_mod_pow2. exact H. Qed.

Lemma code_bits_range : forall c, 0 <= code_bits c <= 255.
Proof.
  intros c. unfold code_bits.
  assert (E : Z.land (Z.shiftr c 8) 255 = Z.shiftr c 8 mod 2 ^ 8) by (apply (Z.land_ones (Z.shiftr c 8) 8); lia).
  rewrite E. pose proof (Z.mod_pos_bound (Z.shiftr c 8) (2 ^ 8) ltac:(lia)). change (2 ^ 8) with 256 in *. lia.
Qed.

Lemma code_op_range : forall c, 0 <= code_op c <= 255.
Proof.
  intros c. unfold code_op.
  assert (E : Z.land c 255 = c mod 2 ^ 8) by (apply (Z.land_ones c 8); lia).
  rewrite E. pose proof (Z.mod_pos_bound c (2 ^ 8) ltac:(lia)). change (2 ^ 8) with 256 in *. lia.
Qed.

(** ** The bit-stream relation *)

Record BS (inp : arr) (f : ffs) (r : iregs) : Prop := mkBS {
  bs_ahead : ir_next r <= f_in f;
  bs_bits : f_bits f = ir_bits r + 8 * (f_in f - ir_next r);
  bs_hold : f_hold f = ir_hold r + sv inp (ir_next r) (Z.to_nat (f_in f - ir_next r)) * 2 ^ ir_bits r;
  bs_clean : 0 <= ir_hold r < 2 ^ ir_bits r
}.

Lemma bs_bits_nonneg : forall inp f r, BS inp f r -> 0 <= ir_bits r.
Proof.
  intros inp f r H. destruct H as [_ _ _ C]. destruct (Z_lt_le_dec (ir_bits r) 0) as [L|L]; [|exact L].
  rewrite Z.pow_neg_r in C by exact L. lia.
Qed.

Lemma BS_fhold_range : forall inp f r, BS inp f r -> Bytes inp (ir_next r) (f_in f) -> 0 <= f_hold f < 2 ^ f_bits f.
Proof.
  intros inp f r H B. pose proof (bs_bits_nonneg _ _ _ H) as B0. destruct H as [A Bi Ho C].
  assert (Sv := sv_range inp (Z.to_nat (f_in f - ir_next r)) (ir_next r) ltac:(intros j Hj; apply B; lia)).
  rewrite Z2Nat.id in Sv by lia.
  rewrite Ho, Bi, Z.pow_add_r by lia.
  pose proof (pow2_pos (ir_bits r) B0). nia.
Qed.

Lemma BS_low : forall inp f r k, BS inp f r -> 0 <= k <= ir_bits r -> f_hold f mod 2 ^ k = ir_hold r mod 2 ^ k.
Proof.
  intros inp f r k H Hk. rewrite (bs_hold _ _ _ H).
  replace (2 ^ ir_bits r) with (2 ^ (ir_bits r - k) * 2 ^ k) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  rewrite Z.mul_assoc. apply Z_mod_plus_full.
Qed.

(** The fast side pulls one byte. *)
Lemma BS_fpull : forall x f r, BS (x_input x) f r -> Bytes (x_input x) (ir_next r) (f_in f + 1) ->
  f_bits f + 8 <= 64 -> BS (x_input x) (fpull x f) r.
Proof.
  intros x f r H B Hb. pose proof (bs_bits_nonneg _ _ _ H) as B0. destruct H as [A Bi Ho C].
  assert (Sv := sv_range (x_input x) (Z.to_nat (f_in f - ir_next r)) (ir_next r)
                  ltac:(intros j Hj; apply B; lia)).
  rewrite Z2Nat.id in Sv by lia.
  assert (Bt := B (f_in f) ltac:(lia)).
  assert (HP : 2 ^ f_bits f = 2 ^ ir_bits r * 2 ^ (8 * (f_in f - ir_next r)))
    by (rewrite Bi, Z.pow_add_r by lia; reflexivity).
  assert (H64 : 2 ^ f_bits f * 256 <= 2 ^ 64)
    by (change 256 with (2 ^ 8); rewrite <- Z.pow_add_r by lia; apply Z.pow_le_mono_r; lia).
  pose proof (pow2_pos (ir_bits r) B0) as P0.
  pose proof (pow2_pos (8 * (f_in f - ir_next r)) ltac:(lia)) as Q0.
  unfold fpull. constructor; cbn [fset_in fset_bits fset_hold f_in f_bits f_hold].
  - lia.
  - rewrite ?wrap32_id by lia. lia.
  - replace (Z.to_nat (f_in f + 1 - ir_next r)) with (S (Z.to_nat (f_in f - ir_next r))) by lia.
    rewrite sv_last. rewrite Z2Nat.id by lia.
    replace (ir_next r + (f_in f - ir_next r)) with (f_in f) by lia.
    unfold shl64. rewrite Z.shiftl_mul_pow2 by lia.
    rewrite (wrap64_id (arr_get (x_input x) (f_in f) * 2 ^ f_bits f)) by nia.
    rewrite Ho. rewrite wrap64_id by (rewrite <- Ho; rewrite HP in *; nia).
    rewrite HP. ring.
  - exact C.
Qed.

(** The slow side pulls one byte the fast side already holds. *)
Lemma BS_pull : forall inp f r, BS inp f r -> ir_next r < f_in f -> Bytes inp (ir_next r) (f_in f) -> f_bits f < 64 ->
  BS inp f (pull_regs (arr_get inp (ir_next r)) r).
Proof.
  intros inp f r H L B H64. pose proof (bs_bits_nonneg _ _ _ H) as B0. destruct H as [A Bi Ho C].
  assert (Bt := B (ir_next r) ltac:(lia)).
  pose proof (pow2_pos (ir_bits r) B0) as P0.
  assert (Hb8 : 2 ^ ir_bits r * 256 <= 2 ^ 64)
    by (change 256 with (2 ^ 8); rewrite <- Z.pow_add_r by lia; apply Z.pow_le_mono_r; lia).
  unfold pull_regs. constructor; cbn [ir_next ir_bits ir_hold].
  - lia.
  - rewrite ?wrap32_id by lia. lia.
  - rewrite ?wrap32_id by lia. unfold shl64. rewrite Z.shiftl_mul_pow2 by lia.
    rewrite (wrap64_id (arr_get inp (ir_next r) * 2 ^ ir_bits r)) by nia.
    rewrite wrap64_id by nia.
    rewrite Ho. replace (Z.to_nat (f_in f - ir_next r)) with (S (Z.to_nat (f_in f - (ir_next r + 1)))) by lia.
    rewrite sv_S. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. ring.
  - rewrite ?wrap32_id by lia. unfold shl64. rewrite Z.shiftl_mul_pow2 by lia.
    rewrite (wrap64_id (arr_get inp (ir_next r) * 2 ^ ir_bits r)) by nia.
    rewrite wrap64_id by nia. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. nia.
Qed.

Definition drop_regs (c : Z) (r : iregs) : iregs :=
  irset_bits (irset_hold r (Z.shiftr (ir_hold r) c)) (wrap32 (ir_bits r - c)).

Lemma DROPBITS_eq : forall c w, DROPBITS c w = ARun tt (wset_r w (drop_regs c (w_r w))).
Proof. reflexivity. Qed.

(** Both sides drop bits the slow side has. *)
Lemma BS_drop : forall inp f r c, BS inp f r -> 0 <= c <= ir_bits r -> f_bits f < 2 ^ 32 ->
  BS inp (fdrop f c) (drop_regs c r).
Proof.
  intros inp f r c H Hc H32. destruct H as [A Bi Ho C].
  pose proof (pow2_pos c ltac:(lia)) as P0. pose proof (pow2_pos (ir_bits r - c) ltac:(lia)) as P1.
  assert (E : 2 ^ ir_bits r = 2 ^ (ir_bits r - c) * 2 ^ c) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  unfold fdrop, drop_regs. constructor; cbn [fset_bits fset_hold f_in f_bits f_hold irset_bits irset_hold
                                               ir_next ir_bits ir_hold].
  - exact A.
  - rewrite ?wrap32_id by lia. lia.
  - rewrite ?wrap32_id by lia. rewrite !Z.shiftr_div_pow2 by lia. rewrite Ho, E.
    rewrite Z.mul_assoc. rewrite Z.div_add by lia. reflexivity.
  - rewrite ?wrap32_id by lia. rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; [lia|]. rewrite Z.mul_comm, <- E. lia.
Qed.

(** ** Register frame *)

Definition RegsSame (r r' : iregs) : Prop :=
  ir_put r' = ir_put r /\ ir_left r' = ir_left r /\ ir_in r' = ir_in r /\ ir_out r' = ir_out r
  /\ ir_ret r' = ir_ret r /\ ir_next r <= ir_next r'.

Lemma RegsSame_refl : forall r, RegsSame r r.
Proof. intros r. unfold RegsSame. lia. Qed.

Lemma RegsSame_trans : forall r1 r2 r3, RegsSame r1 r2 -> RegsSame r2 r3 -> RegsSame r1 r3.
Proof. unfold RegsSame. intros r1 r2 r3 H1 H2. lia. Qed.

Definition Avail (lim : Z) (r : iregs) : Prop := ir_next r + ir_have r = lim /\ 0 <= ir_next r.

(** One slow pull inside the fast side's bytes: it does not leave, and keeps the frame. *)
Lemma slow_pull : forall f lim w,
  BS (ic_input (w_c w)) f (w_r w) -> ir_next (w_r w) < f_in f -> Bytes (ic_input (w_c w)) (ir_next (w_r w)) (f_in f) ->
  f_bits f < 64 -> Avail lim (w_r w) -> f_in f <= lim -> lim < rt_bud ->
  exists w', PULLBYTE w = ARun tt w' /\ w_s w' = w_s w /\ w_c w' = w_c w
    /\ BS (ic_input (w_c w)) f (w_r w') /\ ir_bits (w_r w') = ir_bits (w_r w) + 8
    /\ ir_next (w_r w') = ir_next (w_r w) + 1
    /\ RegsSame (w_r w) (w_r w') /\ Avail lim (w_r w').
Proof.
  intros f lim w Hbs L B H64 [Av A0] Hl H32. pose proof (bs_bits_nonneg _ _ _ Hbs) as B0.
  pose proof (bs_bits _ _ _ Hbs) as Bi.
  eexists. split; [apply pull_eq; lia|]. cbn [w_s w_c w_r wset_r].
  split; [reflexivity|]. split; [reflexivity|]. split; [apply BS_pull; assumption|].
  unfold pull_regs; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
  split; [try apply wrap32_id; lia|]. split; [reflexivity|]. split; [unfold RegsSame; cbn [ir_next ir_put ir_left ir_in ir_out ir_ret]; lia|].
  unfold Avail; cbn [ir_next ir_have]. rewrite ?wrap32_id by lia. lia.
Qed.

(** ** The slow DECODE under the relation *)

Lemma idx_cong : forall a b d m c, 0 <= d -> 0 <= c <= m -> a mod 2 ^ (d + c) = b mod 2 ^ (d + c) ->
  ((a / 2 ^ d) mod 2 ^ m) mod 2 ^ c = ((b / 2 ^ d) mod 2 ^ m) mod 2 ^ c.
Proof.
  intros a b d m c Hd Hc E. rewrite !mod_mod_pow2 by lia. rewrite <- !mod_div_pow2 by lia. rewrite E. reflexivity.
Qed.

Lemma jidx_cong : forall a b d m c, 0 <= d -> 0 <= m -> 0 <= c ->
  a mod 2 ^ (d + Z.min c m) = b mod 2 ^ (d + Z.min c m) ->
  ((a / 2 ^ d) mod 2 ^ m) mod 2 ^ c = ((b / 2 ^ d) mod 2 ^ m) mod 2 ^ c.
Proof.
  intros a b d m c Hd Hm Hc E. destruct (Z.le_ge_cases c m) as [L|L].
  - rewrite Z.min_l in E by lia. exact (idx_cong a b d m c Hd ltac:(lia) E).
  - rewrite Z.min_r in E by lia. f_equal. rewrite <- !mod_div_pow2 by lia. rewrite E. reflexivity.
Qed.

(** [M] bounds the entries' code_bits (root entries: the root; sub-table entries: 15 - root).  The last conjunct:
    either nothing was pulled, or the last pull came within 8 bits of the code's end (replication again: a pull is
    only needed while the slow side's bits are short of the true code). *)
Lemma DEC : forall k p idx need base d m M f lim w,
  (forall h, 0 <= h -> idx h = base + (h / 2 ^ d) mod 2 ^ m) ->
  (forall e, need e = d + code_bits e) ->
  0 <= d -> 0 <= m <= M ->
  rep_on (w_s w) p base m ->
  (forall j, 0 <= j < 2 ^ m -> code_bits (code_at (w_s w) p (base + j)) <= M) ->
  BS (ic_input (w_c w)) f (w_r w) -> d <= ir_bits (w_r w) -> d + M <= f_bits f -> f_bits f < 64 ->
  Avail lim (w_r w) -> f_in f <= lim -> lim < rt_bud ->
  Bytes (ic_input (w_c w)) (ir_next (w_r w)) (f_in f) ->
  d + M - ir_bits (w_r w) <= 8 * Z.of_nat k ->
  exists w', DECODE_k k p idx need w = ARun (code_at (w_s w) p (base + (f_hold f / 2 ^ d) mod 2 ^ m)) w'
    /\ w_s w' = w_s w /\ w_c w' = w_c w /\ BS (ic_input (w_c w)) f (w_r w')
    /\ d + code_bits (code_at (w_s w) p (base + (f_hold f / 2 ^ d) mod 2 ^ m)) <= ir_bits (w_r w')
    /\ RegsSame (w_r w) (w_r w') /\ Avail lim (w_r w')
    /\ ((w' = w /\ code_at (w_s w) p (idx (ir_hold (w_r w))) = code_at (w_s w) p (base + (f_hold f / 2 ^ d) mod 2 ^ m)) \/ ir_bits (w_r w') < d + code_bits (code_at (w_s w) p (base + (f_hold f / 2 ^ d) mod 2 ^ m)) + 8).
Proof.
  induction k as [|k IH];
    intros p idx need base d m M f lim w Hidx Hneed Hd Hm Hrep Hcb Hbs Hdb Hfb H64 Hav Hl H32 Hby Hk.
  - assert (Hb : d + M <= ir_bits (w_r w)) by lia.
    pose proof (bs_clean _ _ _ Hbs) as Cl.
    assert (Ej : (ir_hold (w_r w) / 2 ^ d) mod 2 ^ m = (f_hold f / 2 ^ d) mod 2 ^ m).
    { rewrite <- !mod_div_pow2 by lia. rewrite (BS_low _ _ _ (d + m) Hbs) by lia. reflexivity. }
    cbn [DECODE_k]. cbv [abind HOLD gr gs].
    exists w. rewrite Hidx by lia. rewrite Ej. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Hbs|].
    split; [|split; [apply RegsSame_refl | split; [exact Hav | left; split; reflexivity]]].
    pose proof (Hcb ((f_hold f / 2 ^ d) mod 2 ^ m) ltac:(apply Z.mod_pos_bound; apply pow2_pos; lia)). lia.
  - pose proof (bs_clean _ _ _ Hbs) as Cl. pose proof (bs_bits _ _ _ Hbs) as Bi.
    cbn [DECODE_k]. cbv [abind HOLD gr gs]. rewrite Hidx by lia.
    set (js := (ir_hold (w_r w) / 2 ^ d) mod 2 ^ m).
    set (jf := (f_hold f / 2 ^ d) mod 2 ^ m).
    assert (Rjs : 0 <= js < 2 ^ m) by (apply Z.mod_pos_bound; apply pow2_pos; lia).
    assert (Rjf : 0 <= jf < 2 ^ m) by (apply Z.mod_pos_bound; apply pow2_pos; lia).
    assert (Agree : forall c, 0 <= c -> d + c <= ir_bits (w_r w) -> jf mod 2 ^ c = js mod 2 ^ c).
    { intros c Hc0 Hc. unfold jf, js. apply jidx_cong; [lia | lia | lia |].
      apply (BS_low _ _ _ _ Hbs). lia. }
    rewrite Hneed.
    destruct (Z.leb_spec (d + code_bits (code_at (w_s w) p (base + js))) (ir_bits (w_r w))) as [Acc|Pull].
    + (* accept: replication gives the fast entry *)
      pose proof (code_bits_range (code_at (w_s w) p (base + js))) as Cr.
      assert (Ee : code_at (w_s w) p (base + jf) = code_at (w_s w) p (base + js))
        by (apply (Hrep js jf Rjs Rjf); apply Agree; lia).
      exists w. cbv [aret]. rewrite Ee. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Hbs|]. split; [exact Acc|].
      split; [apply RegsSame_refl | split; [exact Hav | left; split; reflexivity]].
    + (* pull: the slow side lacks bits the fast side has *)
      assert (Cb := Hcb js Rjs).
      assert (Short : ir_bits (w_r w) < d + code_bits (code_at (w_s w) p (base + jf))).
      { destruct (Z_lt_le_dec (ir_bits (w_r w)) (d + code_bits (code_at (w_s w) p (base + jf)))) as [Lt|Ge];
          [exact Lt|].
        pose proof (code_bits_range (code_at (w_s w) p (base + jf))) as Cr.
        assert (Ee : code_at (w_s w) p (base + js) = code_at (w_s w) p (base + jf))
          by (apply (Hrep jf js Rjf Rjs); symmetry; apply Agree; lia).
        rewrite Ee in Pull. lia. }
      assert (L : ir_next (w_r w) < f_in f) by lia.
      destruct (slow_pull f lim w Hbs L Hby H64 Hav Hl H32)
        as (w1 & E1 & S1 & C1 & Bs1 & Bt1 & Nx1 & Rs1 & Av1).
      rewrite E1. rewrite <- S1 in Hrep, Hcb, Short |- *. rewrite <- C1 in Hby, Bs1 |- *.
      destruct (IH p idx need base d m M f lim w1 Hidx Hneed Hd Hm Hrep Hcb Bs1 ltac:(lia) Hfb H64 Av1 Hl H32
                  ltac:(apply (Bytes_sub _ _ _ _ _ Hby); lia) ltac:(lia))
        as (w2 & E2 & S2 & C2 & Bs2 & Nd2 & Rs2 & Av2 & D2).
      exists w2. split; [exact E2|]. split; [exact S2|]. split; [exact C2|]. split; [exact Bs2|].
      split; [exact Nd2|]. split; [exact (RegsSame_trans _ _ _ Rs1 Rs2)|]. split; [exact Av2|].
      right. destruct D2 as [[D2 _]|D2]; [subst w2; lia | exact D2].
Qed.

(** The slow NEEDBITS under the relation. *)
Lemma NEED : forall k n f lim w,
  BS (ic_input (w_c w)) f (w_r w) -> n <= f_bits f -> f_bits f < 64 ->
  Avail lim (w_r w) -> f_in f <= lim -> lim < rt_bud ->
  Bytes (ic_input (w_c w)) (ir_next (w_r w)) (f_in f) ->
  n - ir_bits (w_r w) <= 8 * Z.of_nat k ->
  exists w', NEEDBITS_k k n w = ARun tt w' /\ w_s w' = w_s w /\ w_c w' = w_c w
    /\ BS (ic_input (w_c w)) f (w_r w') /\ n <= ir_bits (w_r w') /\ ir_bits (w_r w) <= ir_bits (w_r w')
    /\ RegsSame (w_r w) (w_r w') /\ Avail lim (w_r w')
    /\ (w' = w \/ ir_bits (w_r w') < n + 8).
Proof.
  induction k as [|k IH]; intros n f lim w Hbs Hn H64 Hav Hl H32 Hby Hk.
  - exists w. cbn [NEEDBITS_k]. cbv [aret]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hbs|]. split; [lia|]. split; [lia|].
    split; [apply RegsSame_refl | split; [exact Hav | left; reflexivity]].
  - pose proof (bs_bits _ _ _ Hbs) as Bi.
    cbn [NEEDBITS_k]. cbv [abind gr aret].
    destruct (Z.ltb_spec (ir_bits (w_r w)) n) as [Lt|Ge].
    + assert (L : ir_next (w_r w) < f_in f) by lia.
      destruct (slow_pull f lim w Hbs L Hby H64 Hav Hl H32)
        as (w1 & E1 & S1 & C1 & Bs1 & Bt1 & Nx1 & Rs1 & Av1).
      rewrite E1. rewrite <- C1 in Hby, Bs1 |- *.
      destruct (IH n f lim w1 Bs1 Hn H64 Av1 Hl H32 ltac:(apply (Bytes_sub _ _ _ _ _ Hby); lia) ltac:(lia))
        as (w2 & E2 & S2 & C2 & Bs2 & Nd2 & Mo2 & Rs2 & Av2 & D2).
      exists w2. split; [exact E2|]. split; [congruence|]. split; [congruence|].
      split; [exact Bs2|]. split; [exact Nd2|]. split; [lia|].
      split; [exact (RegsSame_trans _ _ _ Rs1 Rs2)|]. split; [exact Av2|].
      right. destruct D2 as [D2|D2]; [subst w2; lia | exact D2].
    + exists w. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hbs|]. split; [lia|]. split; [lia|].
      split; [apply RegsSame_refl | split; [exact Hav | left; reflexivity]].
Qed.

End RtBudS.
