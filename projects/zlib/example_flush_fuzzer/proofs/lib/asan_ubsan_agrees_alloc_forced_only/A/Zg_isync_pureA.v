(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate InflateSync.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** one step of syncsearch (inflate.c l.1262-1267) *)
Definition sync_step (got b : Z) : Z :=
  if b =? (if got <? 2 then 0 else 255) then got + 1 else if negb (b =? 0) then 0 else 4 - got.

Lemma ssl_cons : forall b rest got next, got < 4 ->
  syncsearch_loop (b :: rest) got next = syncsearch_loop rest (sync_step got b) (next + 1).
Proof.
  intros b rest got next H. cbn [syncsearch_loop].
  replace (got <? 4) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

Lemma ssl_nil : forall got next, syncsearch_loop [] got next = (got, next).
Proof. reflexivity. Qed.

Lemma ssl_full : forall l got next, 4 <= got -> syncsearch_loop l got next = (got, next).
Proof.
  intros [|b rest] got next H; [reflexivity|]. cbn [syncsearch_loop].
  replace (got <? 4) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma sync_step_hit : forall got b, b = (if got <? 2 then 0 else 255) -> sync_step got b = got + 1.
Proof. intros got b ->. unfold sync_step. rewrite Z.eqb_refl. reflexivity. Qed.

Lemma sync_step_nz : forall got b, b <> (if got <? 2 then 0 else 255) -> b <> 0 -> sync_step got b = 0.
Proof.
  intros got b H1 H2. unfold sync_step.
  rewrite (proj2 (Z.eqb_neq _ _) H1), (proj2 (Z.eqb_neq b 0) H2). reflexivity.
Qed.

Lemma sync_step_z : forall got b, b <> (if got <? 2 then 0 else 255) -> b = 0 -> sync_step got b = 4 - got.
Proof. intros got b H1 ->. unfold sync_step. rewrite (proj2 (Z.eqb_neq _ _) H1). reflexivity. Qed.

Lemma sync_step_range : forall got b, 0 <= got < 4 -> 0 <= sync_step got b <= 4.
Proof.
  intros got b H. unfold sync_step.
  destruct (b =? (if got <? 2 then 0 else 255)); [lia|]. destruct (negb (b =? 0)); lia.
Qed.

(** the machine code's branch-free miss value: `snez a3,a3 ; add a3,a3,-1 ; and a7,a3,a7` leaves k when the byte
    is 0 and 0 otherwise (k = 4 - got) *)
Lemma miss_val : forall u k, 0 <= u -> 0 <= k < 256 ->
  Z.land ((Z.b2z (0 <? u) + -1) mod 18446744073709551616) k = if u =? 0 then k else 0.
Proof.
  intros u k Hu Hk. destruct (Z.ltb_spec 0 u) as [H|H].
  - cbn [Z.b2z]. change ((1 + -1) mod 18446744073709551616) with 0. rewrite Z.land_0_l.
    replace (u =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  - assert (E : u = 0) by lia. subst u. cbn [Z.b2z].
    change ((0 + -1) mod 18446744073709551616) with (Z.ones 64).
    rewrite Z.land_comm, Z.land_ones by lia. rewrite Z.eqb_refl. apply Z.mod_small. lia.
Qed.

(** `sll t0,t0,32 ; srl s6,t0,32` on a count below 2^32 *)
Lemma land32_id : forall x, 0 <= x < 2^32 -> Z.land x 4294967295 = x.
Proof. intros x H. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

(** the bit count as b8 + r, b8 a multiple of 8 and r below 8: `and t0,a5,7`, the 6-bit shift mask of `srl`,
    and `and a5,a5,-8` *)
Lemma bits_low : forall b8 r, 0 <= b8 -> b8 mod 8 = 0 -> 0 <= r < 8 -> Z.land (b8 + r) 7 = r.
Proof.
  intros b8 r H0 Hm Hr. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

Lemma land63_id : forall r, 0 <= r < 64 -> Z.land r 63 = r.
Proof. intros r H. change 63 with (Z.ones 6). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma bits_high : forall b8 r, 0 <= b8 -> b8 mod 8 = 0 -> 0 <= r < 8 -> b8 + r < 2^64 ->
  Z.land (b8 + r) 18446744073709551608 = b8.
Proof.
  intros b8 r H0 Hm Hr Hx. change 18446744073709551608 with (Z.ldiff (Z.ones 64) (Z.ones 3)).
  rewrite Z.ldiff_land, Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia. rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

(** ** sync_enter, the "first time" step, in closed form *)

(** the bit buffer after k byte shifts, and the k bytes drained from it (lowest first) *)
Fixpoint shr8n (h : Z) (k : nat) : Z := match k with O => h | S k' => shr8n (Z.shiftr h 8) k' end.
Fixpoint drain_bytes (h : Z) (k : nat) : list Z :=
  match k with O => [] | S k' => Z.land h 255 :: drain_bytes (Z.shiftr h 8) k' end.

Lemma pb_mode : forall s v, is_bits (iset_mode s v) = is_bits s. Proof. reflexivity. Qed.
Lemma ph_mode : forall s v, is_hold (iset_mode s v) = is_hold s. Proof. reflexivity. Qed.
Lemma pb_hold : forall s v, is_bits (iset_hold s v) = is_bits s. Proof. reflexivity. Qed.
Lemma ph_hold : forall s v, is_hold (iset_hold s v) = v. Proof. reflexivity. Qed.
Lemma pb_bits : forall s v, is_bits (iset_bits s v) = v. Proof. reflexivity. Qed.
Lemma ph_bits : forall s v, is_hold (iset_bits s v) = is_hold s. Proof. reflexivity. Qed.
Lemma pv_have : forall s v, is_have (iset_have s v) = v. Proof. reflexivity. Qed.

(** two rounds of the drain's setters are one *)
Lemma iset_hb2 : forall s a b c d, iset_bits (iset_hold (iset_bits (iset_hold s a) b) c) d = iset_bits (iset_hold s c) d.
Proof. reflexivity. Qed.

Lemma sync_drain_run : forall k fuel s acc, is_bits s = 8 * Z.of_nat k -> (k < fuel)%nat ->
  sync_drain fuel s acc = (iset_bits (iset_hold s (shr8n (is_hold s) k)) 0, acc ++ drain_bytes (is_hold s) k).
Proof.
  induction k as [|k IH]; intros fuel s acc HB HF.
  - destruct fuel as [|f]; [lia|]. cbn [sync_drain shr8n drain_bytes].
    replace (8 <=? is_bits s) with false by (symmetry; apply Z.leb_gt; lia).
    rewrite app_nil_r. f_equal. destruct s. cbn in HB. subst. reflexivity.
  - destruct fuel as [|f]; [lia|]. cbn [sync_drain].
    replace (8 <=? is_bits s) with true by (symmetry; apply Z.leb_le; lia).
    rewrite IH; [| rewrite pb_bits, ?pb_hold; lia | lia].
    rewrite ph_bits, ph_hold. cbn [shr8n drain_bytes]. rewrite iset_hb2. rewrite <- app_assoc. reflexivity.
Qed.

(** the state before the drain: mode SYNC, the partial byte dropped *)
Definition sync_pre (s : inflate_state) : inflate_state :=
  let s := iset_mode s SYNC in
  let k := Z.land (is_bits s) 7 in
  let s := iset_hold s (Z.shiftr (is_hold s) k) in
  iset_bits s (is_bits s - k).

Lemma sync_pre_eq : forall s b8 r, is_bits s = b8 + r -> 0 <= b8 -> b8 mod 8 = 0 -> 0 <= r < 8 ->
  sync_pre s = iset_bits (iset_hold (iset_mode s SYNC) (Z.shiftr (is_hold s) r)) b8.
Proof.
  intros s b8 r HB H0 Hm Hr. unfold sync_pre. cbv zeta.
  rewrite ?pb_hold, ?pb_mode, ?ph_mode. rewrite HB. rewrite (bits_low b8 r) by lia.
  replace (b8 + r - r) with b8 by lia. reflexivity.
Qed.

Lemma sync_enter_sync : forall s, is_mode s = SYNC -> sync_enter s = s.
Proof. intros s H. unfold sync_enter. rewrite H. rewrite Z.eqb_refl. reflexivity. Qed.

(** sync_enter for a state not in SYNC whose bit count is 8 k + r: mode SYNC, the bit buffer shifted out,
    bits 0, have = the count of the search over the k drained bytes *)
Lemma sync_enter_run : forall s (k : nat) r, is_mode s <> SYNC -> is_bits s = 8 * Z.of_nat k + r -> 0 <= r < 8 ->
  sync_enter s = iset_have (iset_bits (iset_hold (iset_mode s SYNC) (shr8n (Z.shiftr (is_hold s) r) k)) 0)
                           (fst (syncsearch_loop (drain_bytes (Z.shiftr (is_hold s) r) k) 0 0)).
Proof.
  intros s k r HM HB Hr.
  assert (E0 : sync_enter s =
               let '(s4, buf) := sync_drain (S (Z.to_nat (Z.shiftr (is_bits (sync_pre s)) 3))) (sync_pre s) [] in
               let s5 := iset_have s4 0 in
               let '(got, _) := syncsearch (is_have s5) buf in iset_have s5 got).
  { unfold sync_enter, sync_pre. replace (is_mode s =? SYNC) with false by (symmetry; apply Z.eqb_neq; exact HM). reflexivity. }
  rewrite E0. clear E0.
  assert (M8 : (8 * Z.of_nat k) mod 8 = 0) by (rewrite Z.mul_comm; apply Z.mod_mul; lia).
  rewrite (sync_pre_eq s (8 * Z.of_nat k) r HB ltac:(lia) M8 Hr).
  rewrite pb_bits.
  replace (Z.to_nat (Z.shiftr (8 * Z.of_nat k) 3)) with k
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; rewrite Z.mul_comm, Z.div_mul by lia; rewrite Nat2Z.id; reflexivity).
  rewrite (sync_drain_run k (S k)); [| rewrite pb_bits; reflexivity | lia].
  rewrite ph_bits, ph_hold. cbn [app]. cbv zeta. rewrite pv_have. unfold syncsearch.
  destruct (syncsearch_loop (drain_bytes (Z.shiftr (is_hold s) r) k) 0 0) as [g n]. cbn [fst].
  reflexivity.
Qed.

(** the value of a stored byte *)
Lemma bz_byte : forall x, bv_unsigned (Z_to_bv 8 x) = Z.land x 255.
Proof.
  intros x. rewrite Z_to_bv_unsigned. change (bv_wrap 8 x) with (x mod 2 ^ 8).
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity.
Qed.

(** a byte list as the model's list of byte values *)
Definition bz8 (d : list byte) : list Z := map (fun c : byte => bv_unsigned c) d.

Lemma bz8_cons : forall c d, bz8 (c :: d) = bv_unsigned c :: bz8 d.
Proof. reflexivity. Qed.

Lemma bz8_length : forall d, length (bz8 d) = length d.
Proof. intros d. unfold bz8. apply length_map. Qed.
