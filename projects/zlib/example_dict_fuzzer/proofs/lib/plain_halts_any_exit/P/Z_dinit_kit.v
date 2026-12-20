(* reloc-r3 857ff8a69e888aa79d92cb5cfc16b70d *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: its proofs adapted for zlib/example_dict_fuzzer. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Lib Require Import Tac Image Arr Bytes.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Import Startup_glue Zh_kit Z_kit Z_dview.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation b0 := (Z_to_bv 8 0).

Definition orc (junk : list byte) (i : Z) : Z := bv_unsigned (nth (Z.to_nat i) junk b0).

Lemma orc_range : forall junk i, 0 <= orc junk i < 256.
Proof. intros junk i. unfold orc. pose proof (bv_unsigned_in_range 8 (nth (Z.to_nat i) junk b0)) as R. change (bv_modulus 8) with 256 in R. exact R. Qed.

Definition sub (junk : list byte) (off n : nat) : list byte := firstn n (skipn off junk).

Lemma sub_length : forall junk off n, (off + n <= length junk)%nat -> length (sub junk off n) = n.
Proof. intros junk off n H. unfold sub. rewrite length_firstn, length_skipn. lia. Qed.

Lemma sub_S : forall junk off n, (off < length junk)%nat -> sub junk off (S n) = nth off junk b0 :: sub junk (S off) n.
Proof.
  intros junk off n H. unfold sub.
  assert (E : skipn off junk = nth off junk b0 :: skipn (S off) junk).
  { revert off H. induction junk as [|x junk IH]; intros off H; cbn [length] in H; [lia|].
    destruct off as [|off]; [reflexivity|]. cbn [skipn nth]. apply IH. lia. }
  rewrite E. reflexivity.
Qed.

Lemma sub_app : forall junk off n k, sub junk off n ++ sub junk (off + n) k = sub junk off (n + k).
Proof.
  intros junk off n k. unfold sub. replace (off + n)%nat with (n + off)%nat by lia. rewrite <- (skipn_skipn n off junk).
  generalize (skipn off junk) as l. intros l. revert l. induction n as [|n IH]; intros l; [reflexivity|].
  destruct l as [|x l]; cbn [skipn firstn Nat.add app].
  - rewrite !firstn_nil. reflexivity.
  - rewrite IH. reflexivity.
Qed.

Fixpoint concat_subs (junk : list byte) (off : Z) (sizes : list nat) : list byte :=
  match sizes with [] => [] | n :: r => sub junk (Z.to_nat off) n ++ concat_subs junk (off + Z.of_nat n) r end.

Lemma concat_subs_eq : forall junk sizes off, 0 <= off -> concat_subs junk off sizes = sub junk (Z.to_nat off) (sum_nat sizes).
Proof.
  intros junk sizes. induction sizes as [|n r IH]; intros off H0; cbn [concat_subs sum_nat].
  - unfold sub. reflexivity.
  - rewrite IH by lia. replace (Z.to_nat (off + Z.of_nat n)) with (Z.to_nat off + n)%nat by lia. apply sub_app.
Qed.

Fixpoint ole (g : Z -> Z) (b : Z) (n : nat) : Z :=
  match n with O => 0 | S n' => g b + 256 * ole g (b + 1) n' end.

Lemma ole_nonneg : forall g, (forall i, 0 <= g i < 256) -> forall n b, 0 <= ole g b n.
Proof. intros g Hg n. induction n as [|n IH]; intros b; cbn [ole]; [lia|]. specialize (IH (b + 1)). specialize (Hg b). lia. Qed.

Lemma ole_app : forall g n k b, ole g b (n + k) = ole g b n + 256 ^ Z.of_nat n * ole g (b + Z.of_nat n) k.
Proof.
  intros g n. induction n as [|n IH]; intros k b.
  - cbn [Nat.add ole]. change (Z.of_nat 0) with 0. rewrite Z.add_0_r. cbn. lia.
  - cbn [Nat.add ole]. rewrite IH. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    replace (b + 1 + Z.of_nat n) with (b + Z.succ (Z.of_nat n)) by lia. ring.
Qed.

Lemma bytes_orc : forall junk n off, (off + n <= length junk)%nat ->
  bytes_le_to_Z (sub junk off n) = ole (orc junk) (Z.of_nat off) n.
Proof.
  intros junk n. induction n as [|n IH]; intros off H.
  - reflexivity.
  - rewrite sub_S by lia. cbn [bytes_le_to_Z ole]. rewrite IH by lia.
    rewrite lor_shiftl8_add.
    + change (orc junk (Z.of_nat off)) with (bv_unsigned (nth (Z.to_nat (Z.of_nat off)) junk b0)).
      rewrite Nat2Z.id. replace (Z.of_nat off + 1) with (Z.of_nat (S off)) by lia. reflexivity.
    + pose proof (bv_unsigned_in_range 8 (nth off junk b0)) as R. change (bv_modulus 8) with 256 in R. exact R.
    + apply ole_nonneg. apply orc_range.
Qed.

Lemma le_ole : forall junk n off, 0 <= off -> off + Z.of_nat n <= Z.of_nat (length junk) ->
  Z_to_le_bytes n (ole (orc junk) off n) = sub junk (Z.to_nat off) n.
Proof.
  intros junk n off H0 H. rewrite <- (Z2Nat.id off) at 1 by lia. rewrite <- bytes_orc by lia.
  rewrite <- (sub_length junk (Z.to_nat off) n) at 1 by lia. apply Z_to_le_bytes_inv.
Qed.

Section Init.
Variable g : Z -> Z.
Hypothesis Hg : forall i, 0 <= g i < 256.

Lemma wrap8_g : forall i, wrap8 (g i) = g i.
Proof. intros i. rewrite wrap8_mod. change (2^8) with 256. apply Z.mod_small. apply Hg. Qed.

Lemma init_u16_ole : forall b i, init_u16 g b i = ole g (b + 2 * i) 2.
Proof. intros b i. unfold init_u16. cbn [ole]. rewrite !wrap8_g. lia. Qed.

Lemma init_u32_ole : forall b i, init_u32 g b i = ole g (b + 4 * i) 4.
Proof.
  intros b i. unfold init_u32. rewrite !init_u16_ole. change 4%nat with (2 + 2)%nat. rewrite ole_app.
  change (256 ^ Z.of_nat 2) with 65536. change (Z.of_nat 2) with 2.
  replace (b + 2 * (2 * i)) with (b + 4 * i) by lia. replace (b + 2 * (2 * i + 1)) with (b + 4 * i + 2) by lia. reflexivity.
Qed.

Lemma init_u64_ole : forall b i, init_u64 g b i = ole g (b + 8 * i) 8.
Proof.
  intros b i. unfold init_u64. rewrite !init_u32_ole. change 8%nat with (4 + 4)%nat. rewrite ole_app.
  change (256 ^ Z.of_nat 4) with 4294967296. change (Z.of_nat 4) with 4.
  replace (b + 4 * (2 * i)) with (b + 8 * i) by lia. replace (b + 4 * (2 * i + 1)) with (b + 8 * i + 4) by lia. reflexivity.
Qed.
End Init.

Lemma le8_Z : forall v, le8 (wz v) = Z_to_le_bytes 8 v.
Proof. intros v. unfold le8, word_to_le_bytes. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z_to_le_bytes_mod. cbn; lia. Qed.
Lemma le4_Z : forall v, le4 (wz v) = Z_to_le_bytes 4 v.
Proof. intros v. unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z_to_le_bytes_mod. cbn; lia. Qed.
Lemma le2_Z : forall v, le2 (wz v) = Z_to_le_bytes 2 v.
Proof. intros v. unfold le2. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z_to_le_bytes_mod. cbn; lia. Qed.

Local Transparent zseq.
Section Cells.
Variable junk : list byte.
Local Notation g := (orc junk).
Local Notation LEN := (Z.of_nat (length junk)).

Lemma le4_orc : forall off, 0 <= off -> off + 4 <= LEN -> le4 (wz (init_u32 g off 0)) = sub junk (Z.to_nat off) 4.
Proof. intros off H0 H. rewrite le4_Z, (init_u32_ole g (orc_range junk)), Z.mul_0_r, Z.add_0_r. apply le_ole; [exact H0| exact H]. Qed.

Lemma le8_orc : forall off, 0 <= off -> off + 8 <= LEN -> le8 (wz (init_u64 g off 0)) = sub junk (Z.to_nat off) 8.
Proof. intros off H0 H. rewrite le8_Z, (init_u64_ole g (orc_range junk)), Z.mul_0_r, Z.add_0_r. apply le_ole; [exact H0| exact H]. Qed.

Definition jw (off : Z) : word := wz (init_u64 g off 0).
Definition jp (off : Z) (n : nat) : list byte := sub junk (Z.to_nat off) n.

Lemma u16_map_seq : forall (f : Z -> Z) off n s, 0 <= off -> off + 2 * Z.of_nat (s + n) <= LEN ->
  (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> f i = ole g (off + 2 * i) 2) ->
  u16s (map (fun i => wz (f i)) (map Z.of_nat (seq s n))) = sub junk (Z.to_nat off + 2 * s) (2 * n).
Proof.
  intros f off n. induction n as [|n IH]; intros s H0 H Hf; [reflexivity|].
  cbn [seq map u16s]. rewrite Hf by lia. rewrite le2_Z, le_ole by lia.
  rewrite (IH (S s)) by (try exact H0; try lia; intros i Hi; apply Hf; lia).
  replace (Z.to_nat (off + 2 * Z.of_nat s)) with (Z.to_nat off + 2 * s)%nat by lia.
  replace (Z.to_nat off + 2 * S s)%nat with (Z.to_nat off + 2 * s + 2)%nat by lia.
  rewrite sub_app. f_equal. lia.
Qed.

Lemma av16_orc : forall (a : arr) off n, 0 <= off -> 0 <= n -> off + 2 * n <= LEN ->
  (forall i, 0 <= i < n -> arr_get a i = ole g (off + 2 * i) 2) ->
  u16s (av16 a n) = sub junk (Z.to_nat off) (Z.to_nat (2 * n)).
Proof.
  intros a off n H0 Hn H Hf. unfold av16, zseq.
  rewrite (u16_map_seq (arr_get a) off (Z.to_nat n) 0) by (try exact H0; try lia; intros i Hi; apply Hf; lia).
  f_equal; lia.
Qed.

Lemma u32_map_seq : forall (f : Z -> Z) off n s, 0 <= off -> off + 4 * Z.of_nat (s + n) <= LEN ->
  (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> Z_to_le_bytes 4 (f i) = Z_to_le_bytes 4 (ole g (off + 4 * i) 4)) ->
  u32s (map (fun i => wz (f i)) (map Z.of_nat (seq s n))) = sub junk (Z.to_nat off + 4 * s) (4 * n).
Proof.
  intros f off n. induction n as [|n IH]; intros s H0 H Hf; [reflexivity|].
  cbn [seq map u32s]. rewrite le4_Z, Hf by lia. rewrite le_ole by lia.
  rewrite (IH (S s)) by (try exact H0; try lia; intros i Hi; apply Hf; lia).
  replace (Z.to_nat (off + 4 * Z.of_nat s)) with (Z.to_nat off + 4 * s)%nat by lia.
  replace (Z.to_nat off + 4 * S s)%nat with (Z.to_nat off + 4 * s + 4)%nat by lia.
  rewrite sub_app. f_equal. lia.
Qed.

End Cells.

Lemma cb_sub : forall m A (junk : list byte) (off n : nat), rw_cells psegs m A [CB (length junk) junk] ->
  (off + n <= length junk)%nat -> rw_cells psegs m (A + Z.of_nat off) [CB n (sub junk off n)].
Proof.
  intros m A junk off n H Hn.
  pose proof (rw_cells_split_CB psegs m A [] (length junk) junk [] [off; n; (length junk - off - n)%nat] H ltac:(cbn [sum_nat]; lia)) as S.
  cbn [app mk_CB_cells] in S.
  change ([CB off (firstn off junk); CB n (firstn n (skipn off junk)); CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))])
    with ([CB off (firstn off junk)] ++ [CB n (firstn n (skipn off junk))] ++ [CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))]) in S.
  apply rw_cells_app in S. destruct S as [_ S]. apply rw_cells_app in S. destruct S as [S _].
  cbn [cells_size csize] in S. rewrite Nat.add_0_r in S. exact S.
Qed.

Lemma cb_subZ : forall m A (junk : list byte) (off n : Z), rw_cells psegs m A [CB (length junk) junk] ->
  0 <= off -> 0 <= n -> off + n <= Z.of_nat (length junk) ->
  rw_cells psegs m (A + off) [CB (Z.to_nat n) (sub junk (Z.to_nat off) (Z.to_nat n))].
Proof.
  intros m A junk off n H H0 Hn HL. rewrite <- (Z2Nat.id off) at 1 by lia. apply cb_sub; [exact H| lia].
Qed.

Lemma ole_zero : forall g n b, (forall k, b <= k < b + Z.of_nat n -> g k = 0) -> ole g b n = 0.
Proof.
  intros g n. induction n as [|n IH]; intros b H; cbn [ole]; [reflexivity|].
  rewrite H by lia. rewrite IH by (intros k Hk; apply H; lia). lia.
Qed.

Lemma jw_zero : forall junk off, 0 <= off -> (forall k, off <= Z.of_nat k < off + 8 -> nth k junk b0 = b0) -> jw junk off = wz 0.
Proof.
  intros junk off H0 HZ. unfold jw. f_equal.
  rewrite (init_u64_ole (orc junk) (orc_range junk)). rewrite Z.add_0_r.
  apply ole_zero. intros k Hk. unfold orc. rewrite HZ by lia. reflexivity.
Qed.

From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg DeflateLz Deflate RefDeflateInitLib RefDeflSafeI5b FillWinModel.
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

Section Recast.
Variable m : mem.
Variable As : Z.
Variable junk : list byte.
Variable b : blk.
Variable cs : cstrm.
Hypothesis H : rw_cells psegs m As [CB (Z.to_nat 5968) junk].
Local Notation g := (orc junk).
Local Notation s0 := (ds_of_oracle (orc junk) b cs).

Lemma recast_len : length junk = Z.to_nat 5968.
Proof. exact (proj1 (proj1 (proj1 H))). Qed.

Lemma recast_lenZ : Z.of_nat (length junk) = 5968.
Proof. rewrite recast_len. lia. Qed.

Local Ltac prep GA off n :=
  pose proof recast_len as LEN; pose proof recast_lenZ as LENZ;
  pose proof H as H'; rewrite <- LEN in H';
  pose proof (cb_subZ m As junk off n H' ltac:(lia) ltac:(lia) ltac:(lia)) as GA; clear H' LEN.

Local Ltac arr_prep GA off n :=
  prep GA off n; apply u8arr_of_rw_cells in GA.

End Recast.

From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Import InitMem Zlib_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation wq := (Z_to_bv 64).

Inductive Box (P : Prop) : Prop := box : P -> Box P.

