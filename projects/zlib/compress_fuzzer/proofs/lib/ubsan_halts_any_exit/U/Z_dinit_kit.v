                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image Arr Bytes.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Startup_glue Z_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zh_kit Z_dview.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Z_dinit_kit: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation b0 := (Z_to_bv 8 0).

Definition orc (junk : list byte) (i : Z) : Z := bv_unsigned (nth (Z.to_nat i) junk b0).

Lemma orc_range : forall junk i, 0 <= orc junk i < 256.
Proof.
  intros junk i. unfold orc. apply bv_unsigned_in_range.
Qed.

Definition sub (junk : list byte) (off n : nat) : list byte := firstn n (skipn off junk).

Lemma sub_length : forall junk off n, (off + n <= length junk)%nat -> length (sub junk off n) = n.
Proof.
  intros junk off n H. unfold sub. rewrite length_firstn, length_skipn. lia.
Qed.







Fixpoint concat_subs (junk : list byte) (off : Z) (sizes : list nat) : list byte :=
  match sizes with [] => [] | n :: r => sub junk (Z.to_nat off) n ++ concat_subs junk (off + Z.of_nat n) r end.

Lemma my_firstn_plus : forall (l : list byte) a b, firstn (a + b) l = firstn a l ++ firstn b (skipn a l).
Proof.
  induction l as [|x l IH]; intros a b.
  - destruct a, b; reflexivity.
  - destruct a as [|a]; simpl.
    + reflexivity.
    + f_equal. apply IH.
Qed.

Lemma sub_app_split : forall junk o a b, sub junk o a ++ sub junk (o + a) b = sub junk o (a + b).
Proof.
  intros junk o a b. unfold sub. rewrite my_firstn_plus, skipn_skipn.
  rewrite (Nat.add_comm a o). reflexivity.
Qed.

Lemma concat_subs_eq : forall junk sizes off, 0 <= off -> concat_subs junk off sizes = sub junk (Z.to_nat off) (sum_nat sizes).
Proof.
  intros junk sizes. induction sizes as [|n r IH]; intros off Hoff; cbn [concat_subs sum_nat].
  - unfold sub. cbn. reflexivity.
  - pose proof (Nat2Z.is_nonneg n) as Hn.
    rewrite IH by lia. rewrite Z2Nat.inj_add by lia. rewrite Nat2Z.id.
    apply sub_app_split.
Qed.

Fixpoint ole (g : Z -> Z) (b : Z) (n : nat) : Z :=
  match n with O => 0 | S n' => g b + 256 * ole g (b + 1) n' end.









Lemma wrap8_id : forall z, 0 <= z < 256 -> wrap8 z = z.
Proof.
  intros z Hz. unfold wrap8.
  replace 255 with (Z.ones 8) by (rewrite Z.ones_equiv; reflexivity).
  rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

Section Init.
Variable g : Z -> Z.
Hypothesis Hg : forall i, 0 <= g i < 256.





Lemma init_u16_ole : forall b i, init_u16 g b i = ole g (b + 2 * i) 2.
Proof using Hg.
  intros b i. unfold init_u16, ole.
  pose proof (Hg (b + 2 * i)) as H1. pose proof (Hg (b + 2 * i + 1)) as H2.
  rewrite (wrap8_id _ H1), (wrap8_id _ H2). cbn [ole]. lia.
Qed.

Lemma init_u32_ole : forall b i, init_u32 g b i = ole g (b + 4 * i) 4.
Proof using Hg.
  intros b i. unfold init_u32.
  rewrite !init_u16_ole.
  replace (b + 2 * (2 * i)) with (b + 4 * i) by lia.
  replace (b + 2 * (2 * i + 1)) with (b + 4 * i + 2) by lia.
  cbn [ole].
  replace (b + 4 * i + 1 + 1 + 1) with (b + 4 * i + 3) by lia.
  replace (b + 4 * i + 1 + 1) with (b + 4 * i + 2) by lia.
  replace (b + 4 * i + 2 + 1) with (b + 4 * i + 3) by lia.
  lia.
Qed.


End Init.

Lemma le8_Z : forall v, le8 (wz v) = Z_to_le_bytes 8 v.
Proof.
  intros v. unfold le8, word_to_le_bytes. rewrite Z_to_bv_unsigned.
  apply Z_to_le_bytes_mod. lia.
Qed.
Lemma le4_Z : forall v, le4 (wz v) = Z_to_le_bytes 4 v.
Proof.
  intros v. unfold le4. rewrite Z_to_bv_unsigned.
  apply Z_to_le_bytes_mod. lia.
Qed.






Local Transparent zseq.
Lemma my_skipn_nth : forall (l : list byte) (k : nat) (d : byte), (k < length l)%nat ->
  skipn k l = nth k l d :: skipn (S k) l.
Proof.
  induction l as [|x l IH]; intros k d Hk; [cbn in Hk; lia|].
  destruct k as [|k]; cbn [skipn nth]; [reflexivity|].
  apply IH. cbn in Hk. lia.
Qed.

Lemma H_shr8 : forall b X, 0 <= b < 256 -> Z.shiftr (b + 256 * X) 8 = X.
Proof.
  intros b X Hb. rewrite Z.shiftr_div_pow2 by lia. lia.
Qed.

Lemma H_bv8 : forall b X, 0 <= b < 256 -> Z_to_bv 8 (b + 256 * X) = Z_to_bv 8 b.
Proof.
  intros b X Hb. apply bv_eq. rewrite !Z_to_bv_unsigned.
  change (bv_wrap 8 (b + 256 * X)) with ((b + 256 * X) mod 2^8)%Z.
  change (bv_wrap 8 b) with (b mod 2^8)%Z. lia.
Qed.

Lemma H_byte : forall x : byte, Z_to_bv 8 (bv_unsigned x) = x.
Proof.
  intros x. apply bv_eq. rewrite Z_to_bv_unsigned.
  rewrite bv_wrap_small by apply bv_unsigned_in_range. reflexivity.
Qed.

Lemma orc_byte : forall junk k, Z_to_bv 8 (orc junk k) = nth (Z.to_nat k) junk b0.
Proof. intros. unfold orc. apply H_byte. Qed.

Lemma H_sub_cons : forall junk (o : Z), 0 <= o -> o < Z.of_nat (length junk) -> forall n,
  sub junk (Z.to_nat o) (S n) = nth (Z.to_nat o) junk b0 :: sub junk (Z.to_nat (o + 1)) n.
Proof.
  intros junk o Ho Hl n. unfold sub.
  replace (Z.to_nat (o + 1)) with (S (Z.to_nat o)) by lia.
  rewrite (my_skipn_nth junk (Z.to_nat o) b0) by lia.
  cbn [firstn]. reflexivity.
Qed.

Lemma zle_sub : forall junk n o, 0 <= o -> o + Z.of_nat n <= Z.of_nat (length junk) ->
  Z_to_le_bytes n (ole (orc junk) o n) = sub junk (Z.to_nat o) n.
Proof.
  intros junk n. induction n as [|n IH]; intros o Ho Hle.
  - unfold sub. cbn. reflexivity.
  - rewrite Nat2Z.inj_succ in Hle.
    cbn [ole Z_to_le_bytes].
    pose proof (orc_range junk o) as Hr.
    rewrite (H_bv8 _ _ Hr), (H_shr8 _ _ Hr).
    rewrite (IH (o + 1)) by lia.
    rewrite orc_byte, (H_sub_cons junk o Ho ltac:(lia) n).
    reflexivity.
Qed.

Lemma ole_app : forall g n m b, ole g b (n + m) = ole g b n + 256 ^ Z.of_nat n * ole g (b + Z.of_nat n) m.
Proof.
  intros g n. induction n as [|n IH]; intros m b.
  - cbn [ole Nat.add Z.of_nat]. rewrite Z.pow_0_r. replace (b + 0) with b by lia. lia.
  - cbn [ole Nat.add]. rewrite (IH m (b + 1)).
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    replace (b + 1 + Z.of_nat n) with (b + Z.of_nat (S n)) by (rewrite Nat2Z.inj_succ; lia).
    replace (Z.succ (Z.of_nat n)) with (Z.of_nat (S n)) by (apply Nat2Z.inj_succ).
    ring.
Qed.

Section Cells.
Variable junk : list byte.
Local Notation g := (orc junk).
Local Notation LEN := (Z.of_nat (length junk)).



Lemma le4_orc : forall off, 0 <= off -> off + 4 <= LEN -> le4 (wz (init_u32 g off 0)) = sub junk (Z.to_nat off) 4.
Proof using.
  intros off Hoff Hlen.
  rewrite (init_u32_ole (orc junk) (orc_range junk)).
  replace (off + 4 * 0) with off by lia.
  rewrite le4_Z.
  apply zle_sub; [assumption | change (Z.of_nat 4) with 4; lia].
Qed.

Lemma le8_orc : forall off, 0 <= off -> off + 8 <= LEN -> le8 (wz (init_u64 g off 0)) = sub junk (Z.to_nat off) 8.
Proof using.
  intros off Hoff Hlen.
  assert (E : init_u64 g off 0 = ole g off 8).
  { unfold init_u64.
    rewrite (init_u32_ole (orc junk) (orc_range junk)), (init_u32_ole (orc junk) (orc_range junk)).
    replace (off + 4 * (2 * 0)) with off by lia.
    replace (off + 4 * (2 * 0 + 1)) with (off + Z.of_nat 4) by (change (Z.of_nat 4) with 4; lia).
    replace (ole g off 8) with (ole g off (4 + 4)) by reflexivity.
    rewrite (ole_app g 4 4 off).
    change (Z.of_nat 4) with 4. replace (256 ^ 4) with 4294967296 by reflexivity.
    replace (2 * 0) with 0 by lia.
    ring_simplify. reflexivity. }
  rewrite E, le8_Z.
  apply zle_sub; [assumption | change (Z.of_nat 8) with 8; lia].
Qed.


Definition jw (off : Z) : word := wz (init_u64 g off 0).
Definition jp (off : Z) (n : nat) : list byte := sub junk (Z.to_nat off) n.







Lemma le2_Z : forall v, le2 (wz v) = Z_to_le_bytes 2 v.
Proof.
  intros v. unfold le2. rewrite Z_to_bv_unsigned.
  apply Z_to_le_bytes_mod. lia.
Qed.

Lemma u16_seq_aux : forall (f : Z -> word) m off, 0 <= off ->
  off + 2 * Z.of_nat m <= Z.of_nat (length junk) ->
  (forall i, 0 <= i < Z.of_nat m -> f i = wz (ole (orc junk) (off + 2 * i) 2)) ->
  u16s (map f (map Z.of_nat (seq 0 m))) = sub junk (Z.to_nat off) (2 * m).
Proof.
  induction m as [|m IH]; intros off Ho Hle Hf.
  - unfold sub. cbn. reflexivity.
  - rewrite Nat2Z.inj_succ in Hle.
    rewrite seq_S, map_app, map_app. cbn [map]. rewrite u16s_app.
    rewrite (IH off Ho ltac:(lia) ltac:(intros i Hi; apply Hf; lia)).
    rewrite (Hf (Z.of_nat m) ltac:(lia)).
    cbn [u16s]. rewrite app_nil_r.
    rewrite le2_Z.
    rewrite (zle_sub junk 2 (off + 2 * Z.of_nat m) ltac:(lia) ltac:(lia)).
    replace (Z.to_nat (off + 2 * Z.of_nat m)) with (Z.to_nat off + 2 * m)%nat by lia.
    replace (2 * S m)%nat with (2 * m + 2)%nat by lia.
    apply sub_app_split.
Qed.

Lemma av16_orc : forall (a : arr) off n, 0 <= off -> 0 <= n -> off + 2 * n <= LEN ->
  (forall i, 0 <= i < n -> arr_get a i = ole g (off + 2 * i) 2) ->
  u16s (av16 a n) = sub junk (Z.to_nat off) (Z.to_nat (2 * n)).
Proof using.
  intros a off n Ho Hn Hle Hf.
  unfold av16, zseq.
  replace (Z.to_nat (2 * n)) with (2 * Z.to_nat n)%nat by lia.
  apply u16_seq_aux; [assumption | rewrite Z2Nat.id by lia; lia |].
  intros i Hi. rewrite Z2Nat.id in Hi by lia. simpl. rewrite (Hf i ltac:(lia)). reflexivity.
Qed.



Lemma u32_aux : forall (f : Z -> Z) off n s, 0 <= off -> off + 4 * Z.of_nat (s + n) <= LEN ->
  (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> Z_to_le_bytes 4 (f i) = Z_to_le_bytes 4 (ole g (off + 4 * i) 4)) ->
  u32s (map (fun i => wz (f i)) (map Z.of_nat (seq s n))) = sub junk (Z.to_nat off + 4 * s) (4 * n).
Proof using.
  intros f off n. induction n as [|n IH]; intros s Ho Hle Hf.
  - cbn. unfold sub. cbn. reflexivity.
  - change (seq s (S n)) with (s :: seq (S s) n).
    cbn [map u32s].
    assert (Hz1 : Z.of_nat (s + S n) = Z.of_nat s + 1 + Z.of_nat n) by (rewrite Nat2Z.inj_add, Nat2Z.inj_succ; lia).
    assert (Hz2 : Z.of_nat (S s + n) = Z.of_nat s + 1 + Z.of_nat n) by (rewrite Nat2Z.inj_add, Nat2Z.inj_succ; lia).
    assert (Hz3 : Z.of_nat (S s) = Z.of_nat s + 1) by (apply Nat2Z.inj_succ).
    rewrite (IH (S s) Ho ltac:(lia) ltac:(intros i Hi; apply Hf; lia)).
    rewrite le4_Z.
    rewrite (Hf (Z.of_nat s) ltac:(lia)).
    rewrite (zle_sub junk 4 (off + 4 * Z.of_nat s) ltac:(lia) ltac:(lia)).
    replace (Z.to_nat (off + 4 * Z.of_nat s)) with (Z.to_nat off + 4 * s)%nat by lia.
    replace (Z.to_nat off + 4 * S s)%nat with (Z.to_nat off + 4 * s + 4)%nat by lia.
    replace (4 * S n)%nat with (4 + 4 * n)%nat by lia.
    apply sub_app_split.
Qed.

Lemma u32_map_seq : forall (f : Z -> Z) off n s, 0 <= off -> off + 4 * Z.of_nat (s + n) <= LEN ->
  (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> Z_to_le_bytes 4 (f i) = Z_to_le_bytes 4 (ole g (off + 4 * i) 4)) ->
  u32s (map (fun i => wz (f i)) (map Z.of_nat (seq s n))) = sub junk (Z.to_nat off + 4 * s) (4 * n).
Proof using. intros. apply u32_aux; assumption. Qed.


End Cells.







Lemma cb_subZ : forall m A (junk : list byte) (off n : Z), rw_cells usegs m A [CB (length junk) junk] ->
  0 <= off -> 0 <= n -> off + n <= Z.of_nat (length junk) ->
  rw_cells usegs m (A + off) [CB (Z.to_nat n) (sub junk (Z.to_nat off) (Z.to_nat n))].
Proof.
  intros m A junk off n H Hoff Hn Hle.
  pose proof H as Hu. apply u8arr_of_rw_cells in Hu.
  pose proof (u8arr_split3 _ _ _ (Z.to_nat off) (Z.to_nat n) Hu ltac:(lia)) as [_ [Hr _]].
  unfold sub. rewrite Z2Nat.id in Hr by lia. exact Hr.
Qed.

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_drep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg DeflateLz Deflate RefDeflateInitLib RefDeflSafeI5b FillWinModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition dsA_raw (pS pPB pPO pGZ pW pP pH : word) (s : deflate_state) (h1 h2 h3 h4 h5 : list byte) : list cell :=
  [C8 pS;
   C4 (wz (ds_status s)); CB 4 h1;
   C8 pPB;
   C8 (wz (ds_pending_buf_size s));
   C8 pPO;
   C8 (wz (ds_pending s));
   C4 (wz (ds_wrap s)); CB 4 h2;
   C8 pGZ;
   C8 (wz (ds_gzindex s));
   C1 (Z_to_bv 8 (ds_method s)); CB 3 h3;
   C4 (wz (ds_last_flush s));
   C4 (wz (ds_w_size s));
   C4 (wz (ds_w_bits s));
   C4 (wz (ds_w_mask s)); CB 4 h4;
   C8 pW;
   C8 (wz (ds_window_size s));
   C8 pP;
   C8 pH;
   C4 (wz (ds_ins_h s));
   C4 (wz (ds_hash_size s));
   C4 (wz (ds_hash_bits s));
   C4 (wz (ds_hash_mask s));
   C4 (wz (ds_hash_shift s)); CB 4 h5;
   C8 (wz (ds_block_start s));
   C4 (wz (ds_match_length s));
   C4 (wz (ds_prev_match s));
   C4 (wz (ds_match_available s));
   C4 (wz (ds_strstart s));
   C4 (wz (ds_match_start s));
   C4 (wz (ds_lookahead s));
   C4 (wz (ds_prev_length s));
   C4 (wz (ds_max_chain_length s));
   C4 (wz (ds_max_lazy_match s));
   C4 (wz (ds_level s));
   C4 (wz (ds_strategy s));
   C4 (wz (ds_good_match s));
   C4 (wz (ds_nice_match s))].

(* 1.4: the tail takes bi_used (junk h3) and slid (junk h4), each followed by a zero pad; high_water at 5952. *)
Definition dsD_raw (pSB : word) (s : deflate_state) (h0 h1 h2 h3 h4 : list byte) : list cell :=
  [CB 7 h0;
   C8 pSB;
   C4 (wz (ds_lit_bufsize s));
   C4 (wz (ds_sym_next s));
   C4 (wz (ds_sym_end s)); CB 4 h1;
   C8 (wz (ds_opt_len s));
   C8 (wz (ds_static_len s));
   C4 (wz (ds_matches s));
   C4 (wz (ds_insert s));
   C2 (wz (ds_bi_buf s)); CB 2 h2;
   C4 (wz (ds_bi_valid s));
   CB 4 h3; C4 (wz 0);
   C8 (wz (ds_high_water s));
   CB 4 h4; C4 (wz 0)].

Lemma wrap32_mod : forall z, wrap32 z = z mod 2^32.
Proof.
  intros z. unfold wrap32.
  replace 4294967295 with (Z.ones 32) by (rewrite Z.ones_equiv; reflexivity).
  rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma swrap32_le : forall x, Z_to_le_bytes 4 (swrap32 x) = Z_to_le_bytes 4 x.
Proof.
  intros x. rewrite <- (Z_to_le_bytes_mod 4 (swrap32 x) 32) by lia.
  rewrite <- (Z_to_le_bytes_mod 4 x 32) by lia. f_equal.
  unfold swrap32, two31. rewrite wrap32_mod. lia.
Qed.

Lemma le4_swrap : forall x, le4 (wz (swrap32 x)) = le4 (wz x).
Proof.
  intros x. apply le4_wz_mod. rewrite Z_to_bv_unsigned.
  change (bv_wrap 64 (swrap32 x)) with ((swrap32 x) mod 2^64)%Z.
  unfold swrap32, two31. rewrite wrap32_mod. lia.
Qed.

Lemma cells_split44 : forall m A pre (a b : word) post, rw_cells usegs m A (pre ++ CB 8 (le4 a ++ le4 b) :: post) ->
  rw_cells usegs m A (pre ++ C4 a :: C4 b :: post).
Proof.
  intros m A pre a b post H.
  unfold rw_cells, cells_at in *. destruct H as [[Hwf Hb] Hw].
  rewrite cells_wf_app in Hwf. destruct Hwf as [Hp Hq].
  cbn [cells_wf cell_wf] in Hq. destruct Hq as [_ Hq].
  assert (Hs : cells_size (pre ++ C4 a :: C4 b :: post) = cells_size (pre ++ CB 8 (le4 a ++ le4 b) :: post))
    by (rewrite !cells_size_app; cbn [cells_size csize]; lia).
  split; [split|].
  - rewrite cells_wf_app. split; [exact Hp|]. cbn [cells_wf cell_wf]. tauto.
  - rewrite cells_bytes_app in Hb |- *. cbn [cells_bytes cbytes] in Hb |- *.
    rewrite ! app_assoc in Hb |- *. exact Hb.
  - rewrite Hs. exact Hw.
Qed.

Lemma rw_cells_of_bytes : forall m A cs n bs, rw_cells usegs m A [CB n bs] -> cells_wf cs ->
  cells_bytes cs = bs -> cells_size cs = n -> rw_cells usegs m A cs.
Proof.
  intros m A cs n bs H Hw Hb Hn. unfold rw_cells, cells_at in *. destruct H as [[Hwf Hbs] Hws].
  cbn [cells_bytes cbytes] in Hbs. rewrite app_nil_r in Hbs.
  cbn [cells_size csize] in Hws. rewrite Nat.add_0_r in Hws.
  split; [split; [exact Hw | rewrite Hb; exact Hbs] | rewrite Hn; exact Hws].
Qed.

Lemma sub_zero : forall (junk : list byte) n o, 0 <= o -> o + Z.of_nat n <= Z.of_nat (length junk) ->
  (forall i : Z, 0 <= i -> i < o + Z.of_nat n -> nth (Z.to_nat i) junk b0 = b0) ->
  sub junk (Z.to_nat o) n = repeat b0 n.
Proof.
  intros junk n. induction n as [|n IH]; intros o Ho Hl Hz.
  - unfold sub. cbn. reflexivity.
  - rewrite Nat2Z.inj_succ in Hl, Hz.
    rewrite (H_sub_cons junk o Ho ltac:(lia) n).
    cbn [repeat]. f_equal.
    + apply Hz; lia.
    + apply IH; try lia. intros i Hi1 Hi2. apply Hz; lia.
Qed.

Lemma le8_swrap : forall x, le8 (wz (swrap64 x)) = le8 (wz x).
Proof.
  intros x. rewrite !le8_Z. rewrite <- (Z_to_le_bytes_mod 8 (swrap64 x) 64) by lia.
  rewrite <- (Z_to_le_bytes_mod 8 x 64) by lia. f_equal.
  unfold swrap64, two63. rewrite wrap64_mod. lia.
Qed.

Lemma leS4 : forall junk off, 0 <= off -> off + 4 <= Z.of_nat (length junk) ->
  le4 (wz (swrap32 (init_u32 (orc junk) off 0))) = sub junk (Z.to_nat off) 4.
Proof. intros junk off Ho Hl. rewrite le4_swrap. apply (le4_orc junk off Ho Hl). Qed.

Lemma leS8 : forall junk off, 0 <= off -> off + 8 <= Z.of_nat (length junk) ->
  le8 (wz (swrap64 (init_u64 (orc junk) off 0))) = sub junk (Z.to_nat off) 8.
Proof. intros junk off Ho Hl. rewrite le8_swrap. apply (le8_orc junk off Ho Hl). Qed.

Lemma le1_orc : forall junk off, 0 <= off -> off + 1 <= Z.of_nat (length junk) ->
  [Z_to_bv 8 (orc junk off)] = sub junk (Z.to_nat off) 1.
Proof.
  intros junk off Ho Hl.
  replace (sub junk (Z.to_nat off) 1) with (sub junk (Z.to_nat off) (S 0)) by reflexivity.
  rewrite (H_sub_cons junk off Ho ltac:(lia) 0), orc_byte.
  unfold sub. cbn [firstn]. reflexivity.
Qed.

Lemma leM : forall junk, 73 <= Z.of_nat (length junk) ->
  [Z_to_bv 8 (init_u8 (orc junk) 72 0)] = sub junk (Z.to_nat 72) 1.
Proof.
  intros junk Hl. unfold init_u8.
  rewrite Z.add_0_r, (wrap8_id _ (orc_range junk 72)).
  exact (le1_orc junk 72 ltac:(lia) ltac:(lia)).
Qed.

Section Recast.
Variable m : mem.
Variable As : Z.
Variable junk : list byte.
Variable b : blk.
Variable cs : cstrm.
Hypothesis H : rw_cells usegs m As [CB (Z.to_nat 5968) junk].
Local Notation g := (orc junk).
Local Notation s0 := (ds_of_oracle (orc junk) b cs).

Lemma recast_len : length junk = Z.to_nat 5968.
Proof using H As m.
  unfold rw_cells, cells_at in H. destruct H as [[Hwf _] _].
  cbn [cells_wf cell_wf] in Hwf. destruct Hwf as [Hl _]. exact Hl.
Qed.

Lemma recast_lenZ : Z.of_nat (length junk) = 5968.
Proof using H As m.
  rewrite recast_len. apply Z2Nat.id. lia.
Qed.

(* 1.4 (this UBSan build): deflateInit2_ clears the whole state block, memset(s, 0, 5968), before the recast. *)
Hypothesis HZ : forall k, 0 <= Z.of_nat k < 5968 -> nth k junk b0 = b0.

Local Ltac prep GA off n :=
  pose proof recast_len as LEN; pose proof recast_lenZ as LENZ;
  pose proof H as H'; rewrite <- LEN in H';
  pose proof (cb_subZ m As junk off n H' ltac:(lia) ltac:(lia) ltac:(lia)) as GA; clear H' LEN.

Lemma recast_A :
  rw_cells usegs m As (dsA_raw (jw junk 0) (jw junk 16) (jw junk 32) (jw junk 56) (jw junk 96) (jw junk 112) (jw junk 120) s0
                         (jp junk 12 4) (jp junk 52 4) (jp junk 73 3) (jp junk 92 4) (jp junk 148 4)).
Proof using H.
  prep GA 0 212.
  rewrite Z.add_0_r in GA.
  apply (rw_cells_of_bytes _ _ _ (Z.to_nat 212) (sub junk (Z.to_nat 0) (Z.to_nat 212)) GA).
  - unfold dsA_raw, jp. cbn [cells_wf cell_wf].
    repeat split; try exact I; try (apply sub_length; lia).
  - replace (Z.to_nat 212) with (sum_nat [8;4;4;8;8;8;8;4;4;8;8;1;3;4;4;4;4;4;8;8;8;8;4;4;4;4;4;4;8;4;4;4;4;4;4;4;4;4;4;4;4;4]%nat)%nat by reflexivity.
    rewrite <- (concat_subs_eq junk [8;4;4;8;8;8;8;4;4;8;8;1;3;4;4;4;4;4;8;8;8;8;4;4;4;4;4;4;8;4;4;4;4;4;4;4;4;4;4;4;4;4]%nat 0) by lia.
    assert (E_st : le4 (wz (ds_status s0)) = sub junk (Z.to_nat 8) 4) by exact (leS4 junk 8 ltac:(lia) ltac:(lia)).
    assert (E_pbs : le8 (wz (ds_pending_buf_size s0)) = sub junk (Z.to_nat 24) 8) by exact (le8_orc junk 24 ltac:(lia) ltac:(lia)).
    assert (E_pen : le8 (wz (ds_pending s0)) = sub junk (Z.to_nat 40) 8) by exact (le8_orc junk 40 ltac:(lia) ltac:(lia)).
    assert (E_wrap : le4 (wz (ds_wrap s0)) = sub junk (Z.to_nat 48) 4) by exact (leS4 junk 48 ltac:(lia) ltac:(lia)).
    assert (E_gz : le8 (wz (ds_gzindex s0)) = sub junk (Z.to_nat 64) 8) by exact (le8_orc junk 64 ltac:(lia) ltac:(lia)).
    assert (E_lf : le4 (wz (ds_last_flush s0)) = sub junk (Z.to_nat 76) 4) by exact (leS4 junk 76 ltac:(lia) ltac:(lia)).
    assert (E_ws : le4 (wz (ds_w_size s0)) = sub junk (Z.to_nat 80) 4) by exact (le4_orc junk 80 ltac:(lia) ltac:(lia)).
    assert (E_wb : le4 (wz (ds_w_bits s0)) = sub junk (Z.to_nat 84) 4) by exact (le4_orc junk 84 ltac:(lia) ltac:(lia)).
    assert (E_wm : le4 (wz (ds_w_mask s0)) = sub junk (Z.to_nat 88) 4) by exact (le4_orc junk 88 ltac:(lia) ltac:(lia)).
    assert (E_wsz : le8 (wz (ds_window_size s0)) = sub junk (Z.to_nat 104) 8) by exact (le8_orc junk 104 ltac:(lia) ltac:(lia)).
    assert (E_ih : le4 (wz (ds_ins_h s0)) = sub junk (Z.to_nat 128) 4) by exact (le4_orc junk 128 ltac:(lia) ltac:(lia)).
    assert (E_hs : le4 (wz (ds_hash_size s0)) = sub junk (Z.to_nat 132) 4) by exact (le4_orc junk 132 ltac:(lia) ltac:(lia)).
    assert (E_hb : le4 (wz (ds_hash_bits s0)) = sub junk (Z.to_nat 136) 4) by exact (le4_orc junk 136 ltac:(lia) ltac:(lia)).
    assert (E_hm : le4 (wz (ds_hash_mask s0)) = sub junk (Z.to_nat 140) 4) by exact (le4_orc junk 140 ltac:(lia) ltac:(lia)).
    assert (E_hsh : le4 (wz (ds_hash_shift s0)) = sub junk (Z.to_nat 144) 4) by exact (le4_orc junk 144 ltac:(lia) ltac:(lia)).
    assert (E_bs : le8 (wz (ds_block_start s0)) = sub junk (Z.to_nat 152) 8) by exact (leS8 junk 152 ltac:(lia) ltac:(lia)).
    assert (E_ml : le4 (wz (ds_match_length s0)) = sub junk (Z.to_nat 160) 4) by exact (le4_orc junk 160 ltac:(lia) ltac:(lia)).
    assert (E_pm : le4 (wz (ds_prev_match s0)) = sub junk (Z.to_nat 164) 4) by exact (le4_orc junk 164 ltac:(lia) ltac:(lia)).
    assert (E_ma : le4 (wz (ds_match_available s0)) = sub junk (Z.to_nat 168) 4) by exact (leS4 junk 168 ltac:(lia) ltac:(lia)).
    assert (E_ss : le4 (wz (ds_strstart s0)) = sub junk (Z.to_nat 172) 4) by exact (le4_orc junk 172 ltac:(lia) ltac:(lia)).
    assert (E_ms : le4 (wz (ds_match_start s0)) = sub junk (Z.to_nat 176) 4) by exact (le4_orc junk 176 ltac:(lia) ltac:(lia)).
    assert (E_la : le4 (wz (ds_lookahead s0)) = sub junk (Z.to_nat 180) 4) by exact (le4_orc junk 180 ltac:(lia) ltac:(lia)).
    assert (E_pl : le4 (wz (ds_prev_length s0)) = sub junk (Z.to_nat 184) 4) by exact (le4_orc junk 184 ltac:(lia) ltac:(lia)).
    assert (E_mc : le4 (wz (ds_max_chain_length s0)) = sub junk (Z.to_nat 188) 4) by exact (le4_orc junk 188 ltac:(lia) ltac:(lia)).
    assert (E_mlz : le4 (wz (ds_max_lazy_match s0)) = sub junk (Z.to_nat 192) 4) by exact (le4_orc junk 192 ltac:(lia) ltac:(lia)).
    assert (E_lv : le4 (wz (ds_level s0)) = sub junk (Z.to_nat 196) 4) by exact (leS4 junk 196 ltac:(lia) ltac:(lia)).
    assert (E_sg : le4 (wz (ds_strategy s0)) = sub junk (Z.to_nat 200) 4) by exact (leS4 junk 200 ltac:(lia) ltac:(lia)).
    assert (E_gm : le4 (wz (ds_good_match s0)) = sub junk (Z.to_nat 204) 4) by exact (le4_orc junk 204 ltac:(lia) ltac:(lia)).
    assert (E_nm : le4 (wz (ds_nice_match s0)) = sub junk (Z.to_nat 208) 4) by exact (leS4 junk 208 ltac:(lia) ltac:(lia)).
    assert (E_m : [Z_to_bv 8 (ds_method s0)] = sub junk (Z.to_nat 72) 1) by exact (leM junk ltac:(lia)).
    unfold dsA_raw, jp. cbn [cells_bytes cbytes].
    unfold jw.
    rewrite (le8_orc junk 0) by lia.
    rewrite (le8_orc junk 16) by lia.
    rewrite (le8_orc junk 32) by lia.
    rewrite (le8_orc junk 56) by lia.
    rewrite (le8_orc junk 96) by lia.
    rewrite (le8_orc junk 112) by lia.
    rewrite (le8_orc junk 120) by lia.
    rewrite E_st, E_pbs, E_pen, E_wrap, E_gz, E_lf, E_ws, E_wb, E_wm, E_wsz, E_ih, E_hs, E_hb, E_hm, E_hsh, E_bs.
    rewrite E_ml, E_pm, E_ma, E_ss, E_ms, E_la, E_pl, E_mc, E_mlz, E_lv, E_sg, E_gm, E_nm, E_m.
    reflexivity.
  - cbn [cells_size csize]. reflexivity.
Qed.

Lemma recast_Bi :
  rw_cells usegs m (As + 2904) (dsBi_cells s0 (jw junk 2904) (jw junk 2920) (jw junk 2928) (jw junk 2944) (jw junk 2952) (jw junk 2968)
                                  (jp junk 2916 4) (jp junk 2940 4) (jp junk 2964 4)).
Proof using H.
  prep GA 2904 72.
  apply (rw_cells_of_bytes _ _ _ (Z.to_nat 72) (sub junk (Z.to_nat 2904) (Z.to_nat 72)) GA).
  - unfold dsBi_cells, jp. cbn [cells_wf cell_wf].
    repeat split; try exact I; try (apply sub_length; lia).
  - replace (Z.to_nat 72) with (sum_nat ([8;4;4;8;8;4;4;8;8;4;4;8]%nat))%nat by reflexivity.
    rewrite <- (concat_subs_eq junk ([8;4;4;8;8;4;4;8;8;4;4;8]%nat) 2904) by lia.
    assert (E1 : le4 (wz (ds_l_max_code s0)) = sub junk (Z.to_nat 2912) 4).
    { replace (ds_l_max_code s0) with (swrap32 (init_u32 (orc junk) 2912 0)) by reflexivity.
      rewrite le4_swrap, (le4_orc junk 2912 ltac:(lia) ltac:(lia)). reflexivity. }
    assert (E2 : le4 (wz (ds_d_max_code s0)) = sub junk (Z.to_nat 2936) 4).
    { replace (ds_d_max_code s0) with (swrap32 (init_u32 (orc junk) 2936 0)) by reflexivity.
      rewrite le4_swrap, (le4_orc junk 2936 ltac:(lia) ltac:(lia)). reflexivity. }
    assert (E3 : le4 (wz (ds_bl_max_code s0)) = sub junk (Z.to_nat 2960) 4).
    { replace (ds_bl_max_code s0) with (swrap32 (init_u32 (orc junk) 2960 0)) by reflexivity.
      rewrite le4_swrap, (le4_orc junk 2960 ltac:(lia) ltac:(lia)). reflexivity. }
    unfold dsBi_cells, jp. cbn [cells_bytes cbytes].
    unfold jw.
    rewrite (le8_orc junk 2904) by lia.
    rewrite (le8_orc junk 2920) by lia.
    rewrite (le8_orc junk 2928) by lia.
    rewrite (le8_orc junk 2944) by lia.
    rewrite (le8_orc junk 2952) by lia.
    rewrite (le8_orc junk 2968) by lia.
    rewrite E1, E2, E3.
    reflexivity.
  - cbn [cells_size csize]. reflexivity.
Qed.

Lemma recast_C : rw_cells usegs m (As + 5300) (dsC_cells s0).
Proof using H.
  prep GA 5300 8.
  unfold dsC_cells.
  change (rw_cells usegs m (As + 5300) [C4 (wz (swrap32 (init_u32 (orc junk) 5300 0))); C4 (wz (swrap32 (init_u32 (orc junk) 5304 0)))]).
  apply (cells_split44 m (As + 5300) [] _ _ []).
  assert (E : le4 (wz (swrap32 (init_u32 (orc junk) 5300 0))) ++ le4 (wz (swrap32 (init_u32 (orc junk) 5304 0)))
              = sub junk (Z.to_nat 5300) (Z.to_nat 8)).
  { rewrite !le4_swrap, (le4_orc junk 5300 ltac:(lia) ltac:(lia)), (le4_orc junk 5304 ltac:(lia) ltac:(lia)).
    replace (Z.to_nat 8) with (4 + 4)%nat by reflexivity.
    replace (Z.to_nat 5304) with (Z.to_nat 5300 + 4)%nat by lia.
    rewrite sub_app_split. reflexivity. }
  rewrite E. exact GA.
Qed.

Lemma recast_D :
  rw_cells usegs m (As + 5881) (dsD_raw (jw junk 5888) s0 (jp junk 5881 7) (jp junk 5908 4) (jp junk 5938 2) (jp junk 5944 4) (jp junk 5960 4)).
Proof using H HZ.
  prep GA 5881 87.
  assert (Lz : forall o (n : nat), 0 <= o -> o + Z.of_nat n <= 5968 -> sub junk (Z.to_nat o) n = repeat b0 n).
  { intros o n Ho Hn. apply sub_zero; [assumption | lia |].
    intros i Hi1 Hi2. apply HZ. rewrite Z2Nat.id by lia. lia. }
  assert (E4 : le4 (wz (ds_lit_bufsize s0)) = repeat b0 4).
  { replace (ds_lit_bufsize s0) with (init_u32 (orc junk) 5896 0) by reflexivity.
    rewrite (le4_orc junk 5896 ltac:(lia) ltac:(lia)), (Lz 5896 (4)%nat ltac:(lia) ltac:(lia)). reflexivity. }
  assert (E5 : le4 (wz (ds_sym_next s0)) = repeat b0 4).
  { replace (ds_sym_next s0) with (init_u32 (orc junk) 5900 0) by reflexivity.
    rewrite (le4_orc junk 5900 ltac:(lia) ltac:(lia)), (Lz 5900 (4)%nat ltac:(lia) ltac:(lia)). reflexivity. }
  assert (E6 : le4 (wz (ds_sym_end s0)) = repeat b0 4).
  { replace (ds_sym_end s0) with (init_u32 (orc junk) 5904 0) by reflexivity.
    rewrite (le4_orc junk 5904 ltac:(lia) ltac:(lia)), (Lz 5904 (4)%nat ltac:(lia) ltac:(lia)). reflexivity. }
  assert (E7 : le8 (wz (ds_opt_len s0)) = repeat b0 8).
  { replace (ds_opt_len s0) with (init_u64 (orc junk) 5912 0) by reflexivity.
    rewrite (le8_orc junk 5912 ltac:(lia) ltac:(lia)), (Lz 5912 (8)%nat ltac:(lia) ltac:(lia)). reflexivity. }
  assert (E8 : le8 (wz (ds_static_len s0)) = repeat b0 8).
  { replace (ds_static_len s0) with (init_u64 (orc junk) 5920 0) by reflexivity.
    rewrite (le8_orc junk 5920 ltac:(lia) ltac:(lia)), (Lz 5920 (8)%nat ltac:(lia) ltac:(lia)). reflexivity. }
  assert (E9 : le4 (wz (ds_matches s0)) = repeat b0 4).
  { replace (ds_matches s0) with (init_u32 (orc junk) 5928 0) by reflexivity.
    rewrite (le4_orc junk 5928 ltac:(lia) ltac:(lia)), (Lz 5928 (4)%nat ltac:(lia) ltac:(lia)). reflexivity. }
  assert (E10 : le4 (wz (ds_insert s0)) = repeat b0 4).
  { replace (ds_insert s0) with (init_u32 (orc junk) 5932 0) by reflexivity.
    rewrite (le4_orc junk 5932 ltac:(lia) ltac:(lia)), (Lz 5932 (4)%nat ltac:(lia) ltac:(lia)). reflexivity. }
  assert (E11 : le2 (wz (ds_bi_buf s0)) = repeat b0 2).
  { replace (ds_bi_buf s0) with (init_u16 (orc junk) 5936 0) by reflexivity.
    rewrite (init_u16_ole (orc junk) (orc_range junk)).
    replace (5936 + 2 * 0) with 5936 by lia.
    rewrite le2_Z, (zle_sub junk 2 5936 ltac:(lia) ltac:(lia)), (Lz 5936 (2)%nat ltac:(lia) ltac:(lia)). reflexivity. }
  assert (E12 : le4 (wz (ds_bi_valid s0)) = repeat b0 4).
  { change (le4 (wz (swrap32 (init_u32 (orc junk) 5940 0))) = repeat b0 4).
    rewrite le4_swrap, (le4_orc junk 5940 ltac:(lia) ltac:(lia)), (Lz 5940 (4)%nat ltac:(lia) ltac:(lia)). reflexivity. }
  assert (E13 : le8 (wz (ds_high_water s0)) = repeat b0 8).
  { replace (ds_high_water s0) with (init_u64 (orc junk) 5944 0) by reflexivity.
    rewrite (le8_orc junk 5944 ltac:(lia) ltac:(lia)), (Lz 5944 (8)%nat ltac:(lia) ltac:(lia)). reflexivity. }
  apply (rw_cells_of_bytes _ _ _ (Z.to_nat 87) (sub junk (Z.to_nat 5881) (Z.to_nat 87)) GA).
  - unfold dsD_raw, jp. cbn [cells_wf cell_wf].
    repeat split; try exact I; try (apply sub_length; lia).
  - unfold dsD_raw, jw, jp. cbn [cells_bytes cbytes].
    rewrite (le8_orc junk 5888 ltac:(lia) ltac:(lia)), (Lz 5888 (8)%nat ltac:(lia) ltac:(lia)).
    rewrite (Lz 5881 (7)%nat ltac:(lia) ltac:(lia)), (Lz 5908 (4)%nat ltac:(lia) ltac:(lia)).
    rewrite (Lz 5938 (2)%nat ltac:(lia) ltac:(lia)), (Lz 5944 (4)%nat ltac:(lia) ltac:(lia)), (Lz 5960 (4)%nat ltac:(lia) ltac:(lia)).
    rewrite E4, E5, E6, E7, E8, E9, E10, E11, E12, E13.
    rewrite (Lz 5881 (Z.to_nat 87) ltac:(lia) ltac:(lia)).
    reflexivity.
  - reflexivity.
Qed.

Local Ltac arr_prep GA off n :=
  prep GA off n; apply u8arr_of_rw_cells in GA.

Lemma recast_lt : dlt m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof using H.
  prep GA 212 2292.
  apply u8arr_of_rw_cells in GA.
  assert (Hct : forall i : Z, 0 <= i < 1146 ->
    ctw (ds_dyn_ltree_fc s0) (ds_dyn_ltree_dl s0) i = wz (ole (orc junk) (212 + 2 * i) 2)).
  { intros i Hi. unfold ctw.
    change (ds_dyn_ltree_fc s0) with (arr_u16_of (orc junk) 212 4 573).
    change (ds_dyn_ltree_dl s0) with (arr_u16_of (orc junk) 214 4 573).
    destruct (Z.even i) eqn:Ev.
    - apply Z.even_spec in Ev. destruct Ev as [j Hj].
      unfold arr_u16_of. rewrite arr_get_init. cbn iota.
      rewrite (init_u16_ole (orc junk) (orc_range junk)).
      replace (i / 2) with j by lia.
      replace (212 + 4 * j + 2 * 0) with (212 + 2 * i) by lia.
      reflexivity.
    - assert (Hodd : Z.odd i = true) by (rewrite <- Z.negb_even, Ev; reflexivity).
      apply Z.odd_spec in Hodd. destruct Hodd as [j Hj].
      unfold arr_u16_of. rewrite arr_get_init. cbn iota.
      rewrite (init_u16_ole (orc junk) (orc_range junk)).
      replace (i / 2) with j by lia.
      replace (214 + 4 * j + 2 * 0) with (212 + 2 * i) by lia.
      reflexivity. }
  unfold dlt. change (dl_As (mkDL 0 As 0 0 0 0 0 0)) with As.
  unfold u16arr, avct, zseq.
  rewrite (u16_seq_aux junk (ctw (ds_dyn_ltree_fc s0) (ds_dyn_ltree_dl s0)) (Z.to_nat (2 * 573)) 212
            ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia)
            (fun i Hi => Hct i ltac:(rewrite Z2Nat.id in Hi by lia; lia))).
  change (u8arr usegs m (As + 212) (sub junk (Z.to_nat 212) (Z.to_nat 2292))).
  exact GA.
Qed.
Lemma recast_dt : ddt m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof using H.
  prep GA 2504 244.
  apply u8arr_of_rw_cells in GA.
  assert (Hct : forall i : Z, 0 <= i < 122 ->
    ctw (ds_dyn_dtree_fc s0) (ds_dyn_dtree_dl s0) i = wz (ole (orc junk) (2504 + 2 * i) 2)).
  { intros i Hi. unfold ctw.
    change (ds_dyn_dtree_fc s0) with (arr_u16_of (orc junk) 2504 4 61).
    change (ds_dyn_dtree_dl s0) with (arr_u16_of (orc junk) 2506 4 61).
    destruct (Z.even i) eqn:Ev.
    - apply Z.even_spec in Ev. destruct Ev as [j Hj].
      unfold arr_u16_of. rewrite arr_get_init. cbn iota.
      rewrite (init_u16_ole (orc junk) (orc_range junk)).
      replace (i / 2) with j by lia.
      replace (2504 + 4 * j + 2 * 0) with (2504 + 2 * i) by lia.
      reflexivity.
    - assert (Hodd : Z.odd i = true) by (rewrite <- Z.negb_even, Ev; reflexivity).
      apply Z.odd_spec in Hodd. destruct Hodd as [j Hj].
      unfold arr_u16_of. rewrite arr_get_init. cbn iota.
      rewrite (init_u16_ole (orc junk) (orc_range junk)).
      replace (i / 2) with j by lia.
      replace (2506 + 4 * j + 2 * 0) with (2504 + 2 * i) by lia.
      reflexivity. }
  unfold ddt. change (dl_As (mkDL 0 As 0 0 0 0 0 0)) with As.
  unfold u16arr, avct, zseq.
  rewrite (u16_seq_aux junk (ctw (ds_dyn_dtree_fc s0) (ds_dyn_dtree_dl s0)) (Z.to_nat (2 * 61)) 2504
            ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia)
            (fun i Hi => Hct i ltac:(rewrite Z2Nat.id in Hi by lia; lia))).
  change (u8arr usegs m (As + 2504) (sub junk (Z.to_nat 2504) (Z.to_nat 244))).
  exact GA.
Qed.
Lemma recast_bt : dbt m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof using H.
  prep GA 2748 156.
  apply u8arr_of_rw_cells in GA.
  assert (Hct : forall i : Z, 0 <= i < 78 ->
    ctw (ds_bl_tree_fc s0) (ds_bl_tree_dl s0) i = wz (ole (orc junk) (2748 + 2 * i) 2)).
  { intros i Hi. unfold ctw.
    change (ds_bl_tree_fc s0) with (arr_u16_of (orc junk) 2748 4 39).
    change (ds_bl_tree_dl s0) with (arr_u16_of (orc junk) 2750 4 39).
    destruct (Z.even i) eqn:Ev.
    - apply Z.even_spec in Ev. destruct Ev as [j Hj].
      unfold arr_u16_of. rewrite arr_get_init. cbn iota.
      rewrite (init_u16_ole (orc junk) (orc_range junk)).
      replace (i / 2) with j by lia.
      replace (2748 + 4 * j + 2 * 0) with (2748 + 2 * i) by lia.
      reflexivity.
    - assert (Hodd : Z.odd i = true) by (rewrite <- Z.negb_even, Ev; reflexivity).
      apply Z.odd_spec in Hodd. destruct Hodd as [j Hj].
      unfold arr_u16_of. rewrite arr_get_init. cbn iota.
      rewrite (init_u16_ole (orc junk) (orc_range junk)).
      replace (i / 2) with j by lia.
      replace (2750 + 4 * j + 2 * 0) with (2748 + 2 * i) by lia.
      reflexivity. }
  unfold dbt. change (dl_As (mkDL 0 As 0 0 0 0 0 0)) with As.
  unfold u16arr, avct, zseq.
  rewrite (u16_seq_aux junk (ctw (ds_bl_tree_fc s0) (ds_bl_tree_dl s0)) (Z.to_nat (2 * 39)) 2748
            ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia)
            (fun i Hi => Hct i ltac:(rewrite Z2Nat.id in Hi by lia; lia))).
  change (u8arr usegs m (As + 2748) (sub junk (Z.to_nat 2748) (Z.to_nat 156))).
  exact GA.
Qed.
Lemma recast_blc : dblc m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof using H.
  prep GA 2976 32.
  apply u8arr_of_rw_cells in GA.
  assert (Hf : forall i : Z, 0 <= i < 16 -> arr_get (ds_bl_count s0) i = ole (orc junk) (2976 + 2 * i) 2).
  { intros i Hi. change (ds_bl_count s0) with (arr_u16_of (orc junk) 2976 2 16).
    unfold arr_u16_of. rewrite arr_get_init.
    rewrite (init_u16_ole (orc junk) (orc_range junk)).
    replace (2976 + 2 * i + 2 * 0) with (2976 + 2 * i) by lia. reflexivity. }
  unfold dblc, u16arr.
  change (u8arr usegs m (As + 2976) (u16s (av16 (ds_bl_count s0) 16))) with (u8arr usegs m (As + 2976) (u16s (av16 (ds_bl_count s0) 16))).
  rewrite (av16_orc junk (ds_bl_count s0) 2976 16 ltac:(lia) ltac:(lia) ltac:(lia) Hf).
  change (u8arr usegs m (As + 2976) (sub junk (Z.to_nat 2976) (Z.to_nat 32))).
  exact GA.
Qed.
Lemma recast_heap : dheap m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof using H.
  prep GA 3008 2292.
  apply u8arr_of_rw_cells in GA.
  unfold u8arr in GA. destruct GA as [Hb Hw].
  unfold dheap, u32arr. change (dl_As (mkDL 0 As 0 0 0 0 0 0)) with As.
  change (ds_heap s0) with (arr_s32_of (orc junk) 3008 4 573).
  assert (Ea : map (fun i => wz (arr_get (arr_s32_of (orc junk) 3008 4 573) i)) (map Z.of_nat (seq 0 (Z.to_nat 573)))
              = map (fun i => wz (swrap32 (init_u32 (orc junk) (3008 + 4 * i) 0))) (map Z.of_nat (seq 0 (Z.to_nat 573)))).
  { apply map_ext_in. intros i _. unfold arr_s32_of. rewrite arr_get_init. reflexivity. }
  assert (Eq : u32s (av32 (arr_s32_of (orc junk) 3008 4 573) 573) = sub junk (Z.to_nat 3008) (Z.to_nat 2292)).
  { unfold av32, zseq. rewrite Ea.
    rewrite (u32_map_seq junk (fun i => swrap32 (init_u32 (orc junk) (3008 + 4 * i) 0)) 3008 (Z.to_nat 573) 0
              ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia)).
    - reflexivity.
    - intros i _. rewrite swrap32_le.
      rewrite (init_u32_ole (orc junk) (orc_range junk)).
      replace (3008 + 4 * i + 4 * 0) with (3008 + 4 * i) by lia. reflexivity. }
  split.
  - rewrite Eq. exact Hb.
  - replace (4 * Z.of_nat (length (av32 (arr_s32_of (orc junk) 3008 4 573) 573)))
      with (Z.of_nat (length (sub junk (Z.to_nat 3008) (Z.to_nat 2292)))) by (rewrite av32_length, sub_length by lia; reflexivity).
    exact Hw.
Qed.
Lemma recast_dep : ddep m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof using H.
  prep GA 5308 573.
  apply u8arr_of_rw_cells in GA.
  unfold ddep. change (dl_As (mkDL 0 As 0 0 0 0 0 0)) with As.
  change (ds_depth s0) with (arr_u8_of (orc junk) 5308 1 573).
  assert (Eq : av8 (arr_u8_of (orc junk) 5308 1 573) 573 = sub junk (Z.to_nat 5308) (Z.to_nat 573)).
  { apply nth_ext with (d := b0) (d' := b0).
    - rewrite av8_length, sub_length by lia. reflexivity.
    - intros k Hk. rewrite av8_length in Hk.
      pose proof (av8_nth (arr_u8_of (orc junk) 5308 1 573) 573 (Z.of_nat k) ltac:(lia)) as Hn.
      rewrite Nat2Z.id in Hn.
      assert (Hlt : (k < length (av8 (arr_u8_of (orc junk) 5308 1 573) 573))%nat) by (rewrite av8_length; exact Hk).
      pose proof (nth_error_nth' _ b0 Hlt) as E.
      rewrite Hn in E. injection E as E'.
      etransitivity; [exact (eq_sym E') |].
      assert (Hv : Z_to_bv 8 (arr_get (arr_u8_of (orc junk) 5308 1 573) (Z.of_nat k)) = nth (Z.to_nat 5308 + k) junk b0).
      { unfold arr_u8_of. rewrite arr_get_init. unfold init_u8.
        replace (5308 + 1 * Z.of_nat k + 0) with (5308 + Z.of_nat k) by lia.
        rewrite (wrap8_id _ (orc_range junk _)), orc_byte.
        replace (Z.to_nat (5308 + Z.of_nat k)) with (Z.to_nat 5308 + k)%nat by lia.
        reflexivity. }
      rewrite Hv. unfold sub. rewrite nth_firstn, (proj2 (Nat.ltb_lt _ _) Hk), nth_skipn.
      reflexivity. }
  rewrite Eq. exact GA.
Qed.
End Recast.

Lemma map_nth_id : forall l : list byte, map (fun k : nat => nth k l b0) (seq 0 (length l)) = l.
Proof.
  intros l. apply nth_ext with (d := b0) (d' := b0).
  - rewrite length_map, length_seq. reflexivity.
  - intros k Hk. rewrite length_map, length_seq in Hk.
    rewrite (nth_indep (map (fun k0 : nat => nth k0 l b0) (seq 0 (length l))) b0
              ((fun k0 : nat => nth k0 l b0) 0%nat)) by (rewrite length_map, length_seq; lia).
    rewrite (map_nth (fun k0 : nat => nth k0 l b0) (seq 0 (length l)) 0%nat k).
    rewrite seq_nth by lia. cbn [Nat.add]. reflexivity.
Qed.

Lemma recast_bytes : forall m A (junk : list byte) n, rw_cells usegs m A [CB (Z.to_nat n) junk] -> 0 <= n ->
  u8arr usegs m A (av8 (blk_bytes (orc junk) n) n).
Proof.
  intros m A junk n H Hn.
  pose proof H as H2. unfold rw_cells, cells_at in H2. destruct H2 as [[Hwf _] _].
  cbn [cells_wf cell_wf] in Hwf. destruct Hwf as [Hl _].
  pose proof H as H3. apply u8arr_of_rw_cells in H3.
  assert (Ea : map (fun k : nat => Z_to_bv 8 (arr_get (blk_bytes (orc junk) n) (Z.of_nat k))) (seq 0 (Z.to_nat n))
               = map (fun k : nat => nth k junk b0) (seq 0 (Z.to_nat n))).
  { apply map_ext_in. intros k _.
    unfold blk_bytes. rewrite arr_get_init. unfold init_u8.
    rewrite Z.add_0_l, (wrap8_id _ (orc_range junk (Z.of_nat k))), orc_byte, Nat2Z.id. reflexivity. }
  unfold av8, zseq. rewrite map_map. rewrite Ea.
  rewrite <- Hl. rewrite map_nth_id. exact H3.
Qed.

Lemma recast_ush : forall m A (junk : list byte) n, rw_cells usegs m A [CB (Z.to_nat (2 * n)) junk] -> 0 <= n ->
  u16arr usegs m A (av16 (blk_ush (orc junk) n) n).
Proof.
  intros m A junk n H Hn.
  pose proof H as H2. unfold rw_cells, cells_at in H2. destruct H2 as [[Hwf _] _].
  cbn [cells_wf cell_wf] in Hwf. destruct Hwf as [Hl _].
  pose proof H as H3. apply u8arr_of_rw_cells in H3.
  assert (Hf : forall i, 0 <= i < n -> arr_get (blk_ush (orc junk) n) i = ole (orc junk) (0 + 2 * i) 2).
  { intros i _. unfold blk_ush. rewrite arr_get_init. apply (init_u16_ole (orc junk) (orc_range junk)). }
  assert (Hb : 0 + 2 * n <= Z.of_nat (length junk)) by (rewrite Hl, Z2Nat.id by lia; lia).
  assert (Es : sub junk (Z.to_nat 0) (Z.to_nat (2 * n)) = junk).
  { unfold sub. replace (Z.to_nat 0) with 0%nat by reflexivity. rewrite <- Hl.
    rewrite skipn_O, firstn_all. reflexivity. }
  unfold u16arr. rewrite (av16_orc junk (blk_ush (orc junk) n) 0 n ltac:(lia) Hn Hb Hf).
  rewrite Es. exact H3.
Qed.

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zlib_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation wq := (Z_to_bv 64).

Lemma relro_clean_of_zl : forall m, zl_statics m -> relro_clean m.
Proof.
  intros m H. unfold zl_statics in H. destruct H as [R [G _]].
  unfold relro_clean. intros a Ha. unfold RELRO_LO, RELRO_HI in Ha.
  destruct (Z_lt_dec (bv_unsigned a) 0x2c4e0) as [Hlt|Hge].
  - apply R. unfold ZL_RELRO_LO, ZL_RELRO_HI. lia.
  - apply G. unfold ZL_GOT_LO, ZL_GOT_HI. lia.
Qed.

Lemma got_zalloc_relro : forall m, relro_clean m ->
  rw_cells usegs m 0x2c538 [C8 (wq 0x2c420)].
Proof.
  intros m RC. unfold relro_clean, RELRO_LO, RELRO_HI in RC.
  apply (InitMem.rw_cells_recast usegs m 0x2c538 [CB 8 (cells_bytes [C8 (wq 0x2c420)])] [C8 (wq 0x2c420)]).
  - apply (InitMem.rw_cells_image0 usegs m 0x2c538 (cells_bytes [C8 (wq 0x2c420)])).
    + intros x Hx. apply RC.
      assert (Hn : Z.of_nat (length (cells_bytes [C8 (wq 0x2c420)])) = 8) by (vm_compute; reflexivity).
      rewrite Hn in Hx. lia.
    + vm_compute; reflexivity.
    + lia.
    + assert (Hn : Z.of_nat (length (cells_bytes [C8 (wq 0x2c420)])) = 8) by (vm_compute; reflexivity).
      rewrite Hn. lia.
  - cbn; repeat split; exact I.
  - vm_compute; reflexivity.
  - reflexivity.
Qed.

Lemma cells_merge44 : forall m A pre (a b : word) post, rw_cells usegs m A (pre ++ C4 a :: C4 b :: post) ->
  rw_cells usegs m A (pre ++ CB 8 (le4 a ++ le4 b) :: post).
Proof.
  intros m A pre a b post H.
  unfold rw_cells, cells_at in *. destruct H as [[Hwf Hb] Hw].
  rewrite cells_wf_app in Hwf. destruct Hwf as [Hp Hq].
  cbn [cells_wf cell_wf] in Hq. destruct Hq as [_ [_ Hq]].
  assert (Hs : cells_size (pre ++ CB 8 (le4 a ++ le4 b) :: post) = cells_size (pre ++ C4 a :: C4 b :: post))
    by (rewrite !cells_size_app; cbn [cells_size csize]; lia).
  split; [split|].
  - rewrite cells_wf_app. split; [exact Hp|]. cbn [cells_wf cell_wf]. split.
    + rewrite length_app, !length_le4. reflexivity.
    + exact Hq.
  - rewrite cells_bytes_app in Hb |- *. cbn [cells_bytes cbytes] in Hb |- *.
    rewrite ! app_assoc in Hb |- *. exact Hb.
  - rewrite Hs. exact Hw.
Qed.

Lemma le8_wq0 : le8 (wq 0) = le4 (wq 0) ++ le4 (wq 0).
Proof. vm_compute. reflexivity. Qed.

Lemma cells_split8_0 : forall m A pre post, rw_cells usegs m A (pre ++ C8 (wq 0) :: post) ->
  rw_cells usegs m A (pre ++ C4 (wq 0) :: C4 (wq 0) :: post).
Proof.
  intros m A pre post H.
  unfold rw_cells, cells_at in *. destruct H as [[Hwf Hb] Hw].
  rewrite cells_wf_app in Hwf. destruct Hwf as [Hp Hq].
  cbn [cells_wf cell_wf] in Hq. destruct Hq as [_ Hq].
  assert (Hs : cells_size (pre ++ C4 (wq 0) :: C4 (wq 0) :: post) = cells_size (pre ++ C8 (wq 0) :: post))
    by (rewrite !cells_size_app; cbn [cells_size csize]; lia).
  split; [split|].
  - rewrite cells_wf_app. split; [exact Hp|]. cbn [cells_wf cell_wf]. tauto.
  - rewrite cells_bytes_app in Hb |- *. cbn [cells_bytes cbytes] in Hb |- *.
    rewrite le8_wq0 in Hb. rewrite ! app_assoc in Hb |- *. exact Hb.
  - rewrite Hs. exact Hw.
Qed.









Lemma le2_zero : le2 (wq 0) = repeat (Z_to_bv 8 (0 mod 256)) 2.
Proof. vm_compute. reflexivity. Qed.

Lemma repeat_add : forall (z : byte) a b, repeat z (a + b) = repeat z a ++ repeat z b.
Proof. intros z a. induction a as [|a IH]; intros b; cbn; [reflexivity|]. f_equal. apply IH. Qed.

Lemma rwC2 : forall m A w, rw_cells usegs m A [C2 w] -> rw_cells usegs m A [CB 2 (le2 w)].
Proof.
  intros m A w H. unfold rw_cells, cells_at in *. destruct H as [[Hwf Hb] Hw].
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [rewrite length_le2; reflexivity | exact I].
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite app_nil_r in Hb. rewrite app_nil_r. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

Lemma u16_zero_aux : forall (a : arr) k s,
  (forall i : Z, Z.of_nat s <= i < Z.of_nat (s + k) -> arr_get a i = 0) ->
  u16s (map (fun i => wz (arr_get a i)) (map Z.of_nat (seq s k))) = repeat (Z_to_bv 8 (0 mod 256)) (2 * k).
Proof.
  intros a k. induction k as [|k IH]; intros s Hf.
  - cbn. reflexivity.
  - change (seq s (S k)) with (s :: seq (S s) k). cbn [map u16s].
    assert (Hs : Z.of_nat (s + S k) = Z.of_nat s + 1 + Z.of_nat k) by (rewrite Nat2Z.inj_add, Nat2Z.inj_succ; lia).
    assert (Hz : Z.of_nat (S s + k) = Z.of_nat s + 1 + Z.of_nat k) by (rewrite Nat2Z.inj_add, Nat2Z.inj_succ; lia).
    assert (Hz3 : Z.of_nat (S s) = Z.of_nat s + 1) by (apply Nat2Z.inj_succ).
    rewrite (Hf (Z.of_nat s) ltac:(lia)).
    rewrite le2_zero.
    rewrite (IH (S s) ltac:(intros i Hi; apply Hf; lia)).
    replace (2 * S k)%nat with (2 + 2 * k)%nat by lia.
    rewrite repeat_add. reflexivity.
Qed.

Lemma dhead_LM_cleared : forall m L X, ds_hash_size X = 32768 -> dlens X ->
  rw_cells usegs m (dl_Ah L) [CB (Z.to_nat 65534) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat 65534))] ->
  rw_cells usegs m (dl_Ah L + 65534) [C2 (wq 0)] -> dhead m L (RefDeflateInitLib.LM X).
Proof.
  intros m L X HX HdX H1 H2.
  unfold dhead, u16arr.
  assert (Hh : forall i : Z, 0 <= i < 32768 -> arr_get (ds_head (RefDeflateInitLib.LM X)) i = 0).
  { intros i Hi.
    assert (E : ds_head (RefDeflateInitLib.LM X) = arr_fill (arr_set (ds_head X) (ds_hash_size X - 1) NIL) 0 (ds_hash_size X - 1) 0).
    { unfold RefDeflateInitLib.LM, clear_hash. reflexivity. }
    rewrite E, arr_get_fill.
    assert (Hlen : arr_len (ds_head X) = 32768) by (exact (ln_head X HdX)).
    destruct (Z.lt_ge_cases i (ds_hash_size X - 1)) as [Hl|Hg].
    - assert (Hc : (0 <=? i) && (i <? 0 + Z.max 0 (ds_hash_size X - 1)) && arr_inb (arr_set (ds_head X) (ds_hash_size X - 1) NIL) i = true).
      { unfold arr_inb. rewrite arr_len_set, Hlen.
        rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt. repeat split; lia. }
      rewrite Hc. reflexivity.
    - assert (Hf1 : (i <? 0 + Z.max 0 (ds_hash_size X - 1)) = false) by (apply Z.ltb_nlt; lia).
      rewrite Hf1, andb_false_r, andb_false_l. cbn.
      assert (Heq : i = ds_hash_size X - 1) by lia.
      rewrite Heq, arr_get_set_same by (rewrite Hlen; lia).
      reflexivity. }
  assert (Hav : u16s (av16 (ds_head (RefDeflateInitLib.LM X)) 32768) = repeat (Z_to_bv 8 (0 mod 256)) (2 * Z.to_nat 32768)).
  { unfold av16, zseq. apply u16_zero_aux. intros i Hi.
    apply Hh. rewrite Nat.add_0_l, Z2Nat.id in Hi by lia. lia. }
  rewrite Hav.
  replace (2 * Z.to_nat 32768)%nat with (Z.to_nat 65534 + 2)%nat by reflexivity.
  rewrite repeat_add, <- le2_zero.
  apply u8arr_app. split.
  - apply u8arr_of_rw_cells in H1. exact H1.
  - replace (length (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat 65534))) with (Z.to_nat 65534)%nat
      by (symmetry; apply List.repeat_length).
    replace (Z.of_nat (Z.to_nat 65534)) with 65534 by reflexivity.
    pose proof (rwC2 _ _ _ H2) as H4. apply u8arr_of_rw_cells in H4. exact H4.
Qed.

Lemma errmsg6_relro : forall m, relro_clean m -> rw_cells usegs m 0x2c450 [C8 (wq 0x10516)].
Proof.
  intros m RC. unfold relro_clean, RELRO_LO, RELRO_HI in RC.
  apply (InitMem.rw_cells_recast usegs m 0x2c450 [CB 8 (cells_bytes [C8 (wq 0x10516)])] [C8 (wq 0x10516)]).
  - apply (InitMem.rw_cells_image0 usegs m 0x2c450 (cells_bytes [C8 (wq 0x10516)])).
    + intros x Hx. apply RC.
      assert (Hn : Z.of_nat (length (cells_bytes [C8 (wq 0x10516)])) = 8) by (vm_compute; reflexivity).
      rewrite Hn in Hx. lia.
    + vm_compute; reflexivity.
    + lia.
    + assert (Hn : Z.of_nat (length (cells_bytes [C8 (wq 0x10516)])) = 8) by (vm_compute; reflexivity).
      rewrite Hn. lia.
  - cbn; repeat split; exact I.
  - vm_compute; reflexivity.
  - reflexivity.
Qed.

Lemma split24 : forall (l : list byte), length l = 24%nat ->
  l = firstn 4 l ++ firstn 4 (skipn 4 l) ++ firstn 8 (skipn 8 l) ++ firstn 8 (skipn 16 l).
Proof.
  intros l Hl.
  destruct l as [|a0 [|a1 [|a2 [|a3 [|a4 [|a5 [|a6 [|a7 [|a8 [|a9 [|a10 [|a11 [|a12 [|a13 [|a14 [|a15 [|a16 [|a17 [|a18 [|a19 [|a20 [|a21 [|a22 [|a23 [|a24 l]]]]]]]]]]]]]]]]]]]]]]]]].
  all: (try (simpl in Hl; lia)).
  all: try reflexivity.
Qed.

Lemma zs_tail_recast : forall m A pre (jrest : list byte), rw_cells usegs m A (pre ++ [CB 24 jrest]) ->
  exists (dt : word) (p3 : list byte) (adl resv : word), rw_cells usegs m A (pre ++ [C4 dt; CB 4 p3; C8 adl; C8 resv]).
Proof.
  intros m A pre jrest H.
  unfold rw_cells, cells_at in *. destruct H as [[Hwf Hb] Hw].
  rewrite cells_wf_app in Hwf. destruct Hwf as [Hp Hq].
  cbn [cells_wf cell_wf] in Hq. destruct Hq as [Hl _].
  assert (L1 : length (firstn 4 jrest) = 4%nat) by (rewrite length_firstn; lia).
  destruct (le4_of_bytes _ L1) as [z1 [Z1 E1]].
  assert (L2 : length (firstn 4 (skipn 4 jrest)) = 4%nat) by (rewrite length_firstn, length_skipn; lia).
  assert (L3 : length (firstn 8 (skipn 8 jrest)) = 8%nat) by (rewrite length_firstn, length_skipn; lia).
  destruct (le8_of_bytes _ L3) as [z3 [Z3 E3]].
  assert (L4 : length (firstn 8 (skipn 16 jrest)) = 8%nat) by (rewrite length_firstn, length_skipn; lia).
  destruct (le8_of_bytes _ L4) as [z4 [Z4 E4]].
  exists (Z_to_bv 64 z1), (firstn 4 (skipn 4 jrest)), (Z_to_bv 64 z3), (Z_to_bv 64 z4).
  assert (Hs : cells_size (pre ++ [C4 (Z_to_bv 64 z1); CB 4 (firstn 4 (skipn 4 jrest)); C8 (Z_to_bv 64 z3); C8 (Z_to_bv 64 z4)]) = cells_size (pre ++ [CB 24 jrest]))
    by (rewrite !cells_size_app; cbn [cells_size csize]; lia).
  split; [split|].
  - rewrite cells_wf_app. split; [exact Hp|]. cbn [cells_wf cell_wf]. tauto.
  - rewrite cells_bytes_app in Hb |- *. cbn [cells_bytes cbytes] in Hb |- *.
    rewrite app_nil_r in Hb. rewrite (split24 jrest Hl) in Hb.
    rewrite E1, E3, E4, app_nil_r. exact Hb.
  - rewrite Hs. exact Hw.
Qed.

Lemma agree_on_trans : forall lo hi m1 m2 m3, agree_on lo hi m1 m2 -> agree_on lo hi m2 m3 -> agree_on lo hi m1 m3.
Proof.
  intros lo hi m1 m2 m3 H1 H2. unfold agree_on in *. intros a Ha.
  destruct (H1 a Ha) as [E1 F1]. destruct (H2 a Ha) as [E2 F2].
  split.
  - rewrite E2. exact E1.
  - intro H. apply F2. apply F1. exact H.
Qed.
Lemma agree_on_refl : forall lo hi m, agree_on lo hi m m.
Proof.
  intros lo hi m. unfold agree_on. intros a _. split; [reflexivity | auto].
Qed.

Inductive Box (P : Prop) : Prop := box : P -> Box P.
Lemma unbox : forall P : Prop, Box P -> P.
Proof. intros P b. destruct b. assumption. Qed.
