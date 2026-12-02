(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 Trees TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require BitsModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout MemRel BitsLib SymEx2Tac SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require SendModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require Import RegsFull BridgeKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require LibInvD.
Import ListNotations.

Open Scope Z_scope.

Definition dp_put (s : deflate_state) (bits : Z) : Z :=
  if bits <? Buf_size - ds_bi_valid s then bits else Buf_size - ds_bi_valid s.

Definition dp_mid (s : deflate_state) (bits value : Z) : deflate_state :=
  set_bi_valid
    (set_bi_buf s (Z.lor (ds_bi_buf s) (wrap16 (Z.shiftl (Z.land value (Z.shiftl 1 (dp_put s bits) - 1)) (ds_bi_valid s)))))
    (ds_bi_valid s + dp_put s bits).

Definition dp_step (s : deflate_state) (bits value : Z) : deflate_state := tr_flush_bits (dp_mid s bits value).

Lemma dp_loop_S : forall f s bits value,
  deflatePrime_loop (S f) s bits value
  = if bits - dp_put s bits =? 0 then dp_step s bits value
    else deflatePrime_loop f (dp_step s bits value) (bits - dp_put s bits) (Z.shiftr value (dp_put s bits)).
Proof. reflexivity. Qed.

Lemma flush_cases : forall s,
  (ds_bi_valid s = 16 /\ tr_flush_bits s = set_bi_valid (set_bi_buf (put_short s (ds_bi_buf s)) 0) 0)
  \/ (8 <= ds_bi_valid s < 16
      /\ tr_flush_bits s = set_bi_valid (set_bi_buf (put_byte s (ds_bi_buf s)) (Z.shiftr (ds_bi_buf s) 8)) (ds_bi_valid s - 8))
  \/ (ds_bi_valid s < 8 /\ tr_flush_bits s = s)
  \/ (16 < ds_bi_valid s).
Proof.
  intros s. unfold tr_flush_bits, bi_flush.
  destruct (Z.eqb_spec (ds_bi_valid s) 16) as [E|E]; [left; split; [exact E | reflexivity]|].
  destruct (Z.leb_spec 8 (ds_bi_valid s)) as [L|L].
  - destruct (Z_lt_ge_dec (ds_bi_valid s) 16) as [H|H]; [right; left; split; [lia | reflexivity]|].
    right; right; right. lia.
  - right; right; left. split; [lia | reflexivity].
Qed.

Lemma flush_inv : forall s, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2^16 ->
  let d := tr_flush_bits s in
  ds_status d = ds_status s /\ ds_wrap d = ds_wrap s /\ ds_level d = ds_level s /\ ds_pending_out d = ds_pending_out s
  /\ ds_strstart d = ds_strstart s /\ ds_lookahead d = ds_lookahead s /\ ds_window_size d = ds_window_size s
  /\ ds_high_water d = ds_high_water s /\ ds_pending_buf_size d = ds_pending_buf_size s
  /\ ds_w_bits d = ds_w_bits s /\ ds_hash_bits d = ds_hash_bits s /\ ds_w_size d = ds_w_size s /\ ds_w_mask d = ds_w_mask s
  /\ ds_hash_size d = ds_hash_size s /\ ds_hash_mask d = ds_hash_mask s /\ ds_hash_shift d = ds_hash_shift s
  /\ ds_lit_bufsize d = ds_lit_bufsize s /\ ds_window d = ds_window s /\ ds_prev d = ds_prev s /\ ds_head d = ds_head s
  /\ arr_len (ds_pending_buf d) = arr_len (ds_pending_buf s) /\ ds_gzhead d = ds_gzhead s
  /\ ds_self_blk d = ds_self_blk s /\ ds_window_blk d = ds_window_blk s /\ ds_prev_blk d = ds_prev_blk s
  /\ ds_head_blk d = ds_head_blk s /\ ds_pending_buf_blk d = ds_pending_buf_blk s
  /\ ds_pending s <= ds_pending d <= ds_pending s + 2
  /\ 0 <= ds_bi_valid d <= 16 /\ (ds_bi_valid s = 16 -> ds_bi_valid d = 0) /\ 0 <= ds_bi_buf d < 2^16
  /\ ((forall i, 0 <= i < arr_len (ds_pending_buf s) -> 0 <= arr_get (ds_pending_buf s) i < 256) ->
      forall i, 0 <= i < arr_len (ds_pending_buf d) -> 0 <= arr_get (ds_pending_buf d) i < 256).
Proof.
  intros s BV BB. cbv zeta.
  assert (W8 : forall c, 0 <= wrap8 c < 256) by (intros c; rewrite BitsModel.wrap8_mod'; apply Z.mod_pos_bound; lia).
  assert (PB : forall (a : arr) k c, (forall i, 0 <= i < arr_len a -> 0 <= arr_get a i < 256) ->
                 forall i, 0 <= i < arr_len (arr_set a k (wrap8 c)) -> 0 <= arr_get (arr_set a k (wrap8 c)) i < 256).
  { intros a k c H i Hi. rewrite arr_len_set in Hi. rewrite arr_get_set.
    destruct ((k =? i) && arr_inb a k)%bool; [apply W8 | apply H; exact Hi]. }
  destruct (flush_cases s) as [(E & ->)|[(E & ->)|[(E & ->)|E]]]; [| | |lia].
  - unfold put_short, put_byte. cbn -[arr_set arr_get arr_len wrap8 wrap16 Z.shiftr Z.land].
    repeat match goal with |- _ /\ _ => split end; try reflexivity; try lia; try (rewrite !arr_len_set; reflexivity).
    intros H. apply PB. apply PB. exact H.
  - unfold put_byte. cbn -[arr_set arr_get arr_len wrap8 wrap16 Z.shiftr Z.land].
    repeat match goal with |- _ /\ _ => split end; try reflexivity; try lia; try (rewrite !arr_len_set; reflexivity).
    + rewrite Z.shiftr_div_pow2 by lia. apply Z.div_pos; lia.
    + rewrite Z.shiftr_div_pow2 by lia. apply (Z.le_lt_trans _ (ds_bi_buf s / 2^0)).
      * apply Z.div_le_compat_l; [lia | split; [lia | apply Z.pow_le_mono_r; lia]].
      * rewrite Z.pow_0_r, Z.div_1_r. lia.
    + intros H. apply PB. exact H.
  - repeat match goal with |- _ /\ _ => split end; try reflexivity; try lia.
    intros H. exact H.
Qed.

Lemma lor16 : forall a b, 0 <= a < 2^16 -> 0 <= b < 2^16 -> 0 <= Z.lor a b < 2^16.
Proof.
  intros a b Ha Hb. split; [apply Z.lor_nonneg; lia|].
  assert (E : Z.shiftr (Z.lor a b) 16 = 0).
  { rewrite Z.shiftr_lor, !Z.shiftr_div_pow2 by lia. rewrite (Z.div_small a), (Z.div_small b) by lia. reflexivity. }
  rewrite Z.shiftr_div_pow2 in E by lia.
  pose proof (Z.mod_pos_bound (Z.lor a b) (2^16) ltac:(lia)). pose proof (Z.div_mod (Z.lor a b) (2^16) ltac:(lia)). lia.
Qed.

Lemma dp_put_range : forall s bits, 0 <= ds_bi_valid s <= 16 -> 0 <= bits ->
  0 <= dp_put s bits <= Buf_size - ds_bi_valid s /\ dp_put s bits <= bits.
Proof. intros s bits H1 H2. unfold dp_put, Buf_size. destruct (Z.ltb_spec bits (16 - ds_bi_valid s)); lia. Qed.

Lemma dp_second : forall X bits value, 0 <= ds_bi_valid X <= 16 -> 0 <= bits <= 16 -> bits - dp_put X bits <> 0 ->
  ds_bi_valid X + dp_put X bits = 16
  /\ (ds_bi_valid (dp_step X bits value) = 0 ->
      0 < bits - dp_put X bits <= 16 /\ (bits - dp_put X bits) - dp_put (dp_step X bits value) (bits - dp_put X bits) = 0).
Proof.
  intros X bits value BV BR NZ.
  assert (PE : dp_put X bits = 16 - ds_bi_valid X /\ 16 - ds_bi_valid X <= bits).
  { revert NZ. unfold dp_put, Buf_size. destruct (Z.ltb_spec bits (16 - ds_bi_valid X)); lia. }
  destruct PE as (PE & PL). rewrite PE in *. split; [lia|]. intros E.
  unfold dp_put. rewrite E. unfold Buf_size.
  destruct (Z.ltb_spec (bits - (16 - ds_bi_valid X)) (16 - 0)); lia.
Qed.
