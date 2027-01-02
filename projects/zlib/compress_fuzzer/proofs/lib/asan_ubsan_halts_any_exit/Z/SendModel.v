(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/SendModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ScanModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_SendModel () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8Buf_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bi_validI47Corelib4Init9Datatypes4bool00I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap16C56Stdlib6ZArith6BinInt1Z3lorC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_bi_bufC56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_setC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface5wrap8C56Stdlib6ZArith6BinInt1Z4landK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6shiftrK47Corelib7Numbers7BinNums8positive02K47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees9send_bitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9SendModel4upd4".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition upd4 (s : deflate_state) (pb : arr) (pd bb bv : Z) : deflate_state :=
  set_bi_valid (set_bi_buf (set_pending (set_pending_buf s pb) pd) bb) bv.

Lemma send_bits_shape : forall s v l,
  send_bits s v l = upd4 s (ds_pending_buf (send_bits s v l)) (ds_pending (send_bits s v l))
                           (ds_bi_buf (send_bits s v l)) (ds_bi_valid (send_bits s v l)).
Proof.
  ltac2:(KReplay.run1 (kr_t_SendModel ()) [] "p%1p'2g0000S10g001US11Q11g0023g002PS12g002mS13f0O2g004KS14f2O1O2g005lS15Q15g006LS16Q10Q15Q10f0g006fS17g008HS18g009hS19g00;IS1:Q19Q1:Q18f4g00<nS1;g00>DS1<g00>aS1=f4O1g00@@S1>Q1;f3O1Q14f4O1O2O2O1O2S1?g00@`S1@Q11g00B7S1AQ1?O1g00C[S1BQ1?O1g00E;S1Cg00FPS1DQ1=Q1?O1S1Eg00FnS1Fg00GLS1GQ1GQ1GQ1GQ1GQ1GQ1Gg00H1S1HO1O1O1O1O1O1O1O1S1IO2O1O4O2S1Jg00HVS1KQ1BQ1JO1Q1FQ1HO1O2O2S1LQ1@Q11Q1AQ1LO1Q1BQ1LO1Q1Cg00I3S1MQ1;Q1EO1Q1Fg00ISS1NQ1NQ1NQ1HO1O1O1O1S1OO2O1O4O2S1PQ1KQ1BQ1PO1Q1FQ1HO1O2O2S1QQ1MQ1;f3O1Q12Q13Q14Q1QO1O2O2O2S1RQ12Q1KQ14Q1RO1f2O2Q13O2O2Q17Q1?Q1KQ14Q1?O1f2O2O2n0100000020100S1SQ17Q18Q19Q1:f4Q1AQ1SO1O2Q1BQ1SO1O2Q1=Q1SO1O2Q14Q1SO1O2O3f0g00J8S1TQ10Q17Q18Q19Q1:f3Q1AQ17Q18Q19Q1:Q19Q1:Q18f3Q1;Q1<Q1=f3O1Q1>Q1;f2O1Q14f3O1O2O2O1O2S1UQ1@Q11Q1AQ1UO1Q1BQ1UO1Q1CQ1DQ1=Q1UO1S1VQ1IO2O1O4O2S1WQ1KQ1BQ1WO1Q1FQ1HO1O2O2S1XQ1@Q11Q1AQ1XO1Q1BQ1XO1Q1CQ1MQ1;Q1VO1Q1OO2O1O4O2S1YQ1KQ1BQ1YO1Q1FQ1HO1O2O2S1ZQ1MQ1;f2O1Q12Q13Q14Q1ZO1O2O2O2S1[Q12Q1KQ14Q1[O1f1O2Q13O2O2S1\O1O2Q1BQ1\O1O2Q1=Q1\O1O2Q14Q1\O1O2O2Q1TQ10Q17Q18Q19Q1:f3Q1AQ17Q1UQ1KQ14Q1UO1f1O2O2S1]O1O2Q1BQ1]O1O2Q1=Q1]O1O2Q14Q1]O1O2O2i201bn0112001020101pB2120Q16Q10g00JRf2f1f0O3S1^g00Kjf2Q1AQ1^O1Q1BQ1^O1Q1=Q1^O1Q14Q1^O1O5O3ei211lpB0121i221vpB0122i231spB0123o").
Qed.

Lemma upd4_tree_fc : forall s pb pd bb bv t, tree_fc (upd4 s pb pd bb bv) t = tree_fc s t.
Proof. intros s pb pd bb bv [| |]; reflexivity. Qed.
Lemma upd4_tree_dl : forall s pb pd bb bv t, tree_dl (upd4 s pb pd bb bv) t = tree_dl s t.
Proof. intros s pb pd bb bv [| |]; reflexivity. Qed.

Lemma sb_tree_fc : forall s v l t, tree_fc (send_bits s v l) t = tree_fc s t.
Proof. intros. rewrite send_bits_shape. apply upd4_tree_fc. Qed.
Lemma sb_tree_dl : forall s v l t, tree_dl (send_bits s v l) t = tree_dl s t.
Proof. intros. rewrite send_bits_shape. apply upd4_tree_dl. Qed.
Lemma sb_Len : forall s v l t n, Len (send_bits s v l) t n = Len s t n.
Proof. intros. unfold Len. rewrite sb_tree_dl. reflexivity. Qed.
Lemma sb_Code : forall s v l t n, Code (send_bits s v l) t n = Code s t n.
Proof. intros. unfold Code. rewrite sb_tree_fc. reflexivity. Qed.
Lemma sb_pbl : forall s v l, arr_len (ds_pending_buf (send_bits s v l)) = arr_len (ds_pending_buf s).
Proof.
  intros s v l. unfold send_bits, put_short, put_byte.
  destruct (Buf_size - l <? ds_bi_valid s); dsred; rewrite ?arr_len_set; reflexivity.
Qed.
Lemma sb_lens : forall s v l, tree_lens s -> tree_lens (send_bits s v l).
Proof. intros s v l H. rewrite send_bits_shape. unfold upd4, tree_lens in *. dsred. exact H. Qed.

Lemma wrap16_szwrap32 : forall x, wrap16 (SymEx2Expr.szwrap 32 x) = wrap16 x.
Proof.
  intros x. rewrite !wrap16_mod'. rewrite <- (mod_pow2_mod_pow2 (SymEx2Expr.szwrap 32 x) 32 16) by lia.
  rewrite SymEx2Expr.szwrap_eqm by lia. apply mod_pow2_mod_pow2. lia.
Qed.

Definition BINV (PBL : Z) (s : deflate_state) : Prop :=
  0 <= ds_bi_valid s <= 16 /\ 0 <= ds_bi_buf s < 2 ^ 16 /\ 0 <= ds_pending s <= PBL.

Definition sb_room (PBL : Z) (s : deflate_state) (l : Z) : Prop :=
  Buf_size - l < ds_bi_valid s -> ds_pending s + 2 <= PBL.

Lemma wrap16_range' : forall z, 0 <= wrap16 z < 2 ^ 16.
Proof. intros z. rewrite wrap16_mod'. apply Z.mod_pos_bound. lia. Qed.

Lemma send_bits_BINV : forall PBL s v l,
  BINV PBL s -> 0 <= l <= 16 -> sb_room PBL s l -> BINV PBL (send_bits s v l).
Proof.
  intros PBL s v l (Hbv & Hbb & Hpd) Hl Hroom. unfold sb_room, Buf_size in *.
  unfold send_bits, Buf_size, put_short, put_byte, BINV.
  destruct (Z.ltb_spec (16 - l) (ds_bi_valid s)) as [C|C]; dsred.
  - specialize (Hroom C). split; [lia|]. split; [|lia].
    pose proof (wrap16_range' v) as W. rewrite Z.shiftr_div_pow2 by lia.
    pose proof (Z.pow_pos_nonneg 2 (16 - ds_bi_valid s) ltac:(lia) ltac:(lia)).
    split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. nia.
  - split; [lia|]. split; [apply wrap16_range'|]. lia.
Qed.

Fixpoint sbs_run (s : deflate_state) (cs : list (Z * Z)) : deflate_state :=
  match cs with
  | [] => s
  | (v, l) :: r => sbs_run (send_bits s v l) r
  end.

Fixpoint sbs_ok (PBL : Z) (s : deflate_state) (cs : list (Z * Z)) : Prop :=
  match cs with
  | [] => True
  | (v, l) :: r => 0 <= l <= 16 /\ sb_room PBL s l /\ sbs_ok PBL (send_bits s v l) r
  end.

Lemma sbs_run_app : forall s a b, sbs_run s (a ++ b) = sbs_run (sbs_run s a) b.
Proof. intros s a. revert s. induction a as [|[v l] a IH]; intros; [reflexivity|]. cbn. apply IH. Qed.

Lemma sbs_BINV : forall PBL cs s, BINV PBL s -> sbs_ok PBL s cs -> BINV PBL (sbs_run s cs).
Proof.
  induction cs as [|[v l] cs IH]; intros s HB Hok; [exact HB|].
  cbn in *. destruct Hok as (Hl & Hr & Hok). apply IH; [apply send_bits_BINV; assumption | exact Hok].
Qed.

Lemma sbs_tree_fc : forall cs s t, tree_fc (sbs_run s cs) t = tree_fc s t.
Proof. induction cs as [|[v l] cs IH]; intros; [reflexivity|]. cbn. rewrite IH. apply sb_tree_fc. Qed.
Lemma sbs_tree_dl : forall cs s t, tree_dl (sbs_run s cs) t = tree_dl s t.
Proof. induction cs as [|[v l] cs IH]; intros; [reflexivity|]. cbn. rewrite IH. apply sb_tree_dl. Qed.
Lemma sbs_Len : forall cs s t n, Len (sbs_run s cs) t n = Len s t n.
Proof. intros. unfold Len. rewrite sbs_tree_dl. reflexivity. Qed.
Lemma sbs_Code : forall cs s t n, Code (sbs_run s cs) t n = Code s t n.
Proof. intros. unfold Code. rewrite sbs_tree_fc. reflexivity. Qed.
Lemma sbs_pbl : forall cs s, arr_len (ds_pending_buf (sbs_run s cs)) = arr_len (ds_pending_buf s).
Proof. induction cs as [|[v l] cs IH]; intros; [reflexivity|]. cbn. rewrite IH. apply sb_pbl. Qed.

Definition blc (s : deflate_state) (c : Z) : Z * Z := (Code s TB c, Len s TB c).

Definition st_calls (s : deflate_state) (mn curlen prevlen count : Z) : list (Z * Z) :=
  if count <? mn then repeat (blc s curlen) (Z.to_nat count)
  else if negb (curlen =? 0) then
    (if negb (curlen =? prevlen) then [blc s curlen] else [])
      ++ [blc s REP_3_6; ((if negb (curlen =? prevlen) then count - 1 else count) - 3, 2)]
  else if count <=? 10 then [blc s REPZ_3_10; (count - 3, 3)]
  else [blc s REPZ_11_138; (count - 11, 7)].

Lemma send_tree_rep_sbs : forall k s c count,
  (1 <= k)%nat -> count = Z.of_nat k ->
  send_tree_rep k s c count = sbs_run s (repeat (blc s c) k).
Proof.
  induction k as [|k IH]; intros s c count Hk Hc; [lia|].
  cbn [send_tree_rep repeat sbs_run]. unfold send_dcode, blc.
  destruct k as [|k'].
  - cbn [repeat sbs_run]. replace (count - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity.
  - replace (count - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    rewrite (IH _ c (count - 1)) by lia.
    unfold blc. rewrite sb_Code, sb_Len. reflexivity.
Qed.

Lemma send_loop_S : forall f s t mc n prevlen nextlen count mx mn,
  1 <= mn ->
  send_tree_loop (S f) s t mc n prevlen nextlen count mx mn =
    if n <=? mc then
      let curlen := nextlen in
      let nextlen' := Len s t (n + 1) in
      let count' := count + 1 in
      if (count' <? mx) && (curlen =? nextlen') then
        send_tree_loop f s t mc (n + 1) prevlen nextlen' count' mx mn
      else
        let '(mx', mn') := tree_counts curlen nextlen' in
        send_tree_loop f (sbs_run s (st_calls s mn curlen prevlen count')) t mc (n + 1)
                       curlen nextlen' 0 mx' mn'
    else s.
Proof.
  intros f s t mc n prevlen nextlen count mx mn Hmn. intros. cbn [send_tree_loop].
  destruct (n <=? mc); [|reflexivity]. cbv zeta.
  destruct ((count + 1 <? mx) && (nextlen =? Len s t (n + 1))); [reflexivity|].
  unfold st_calls.
  destruct (Z.ltb_spec (count + 1) mn) as [C1|C1].
  - destruct (Z_le_gt_dec 0 count).
    + rewrite (send_tree_rep_sbs (Z.to_nat (count + 1)) s nextlen (count + 1)) by lia. reflexivity.
    +
      replace (Z.to_nat (count + 1)) with 0%nat by lia. reflexivity.
  - destruct (negb (nextlen =? 0)).
    + unfold send_dcode, blc. destruct (negb (nextlen =? prevlen)); cbn [sbs_run app]; rewrite ?sb_Code, ?sb_Len; reflexivity.
    + unfold send_dcode, blc. destruct (count + 1 <=? 10); cbn [sbs_run]; reflexivity.
Qed.

Lemma send_loop_0 : forall s t mc n p q c mx mn, send_tree_loop 0 s t mc n p q c mx mn = s.
Proof. reflexivity. Qed.
Lemma send_loop_out : forall f s t mc n p q c mx mn, mc < n -> send_tree_loop f s t mc n p q c mx mn = s.
Proof.
  intros [|f] s t mc n p q c mx mn H; [reflexivity|]. cbn [send_tree_loop].
  destruct (Z.leb_spec n mc); [lia | reflexivity].
Qed.

Fixpoint send_tree_ok (PBL : Z) (fuel : nat) (s : deflate_state) (t : tree_id) (mc n : Z)
         (prevlen nextlen count mx mn : Z) : Prop :=
  match fuel with
  | O => True
  | S f =>
      if n <=? mc then
        let curlen := nextlen in
        let nextlen' := Len s t (n + 1) in
        let count' := count + 1 in
        if (count' <? mx) && (curlen =? nextlen') then
          send_tree_ok PBL f s t mc (n + 1) prevlen nextlen' count' mx mn
        else
          let cs := st_calls s mn curlen prevlen count' in
          let '(mx', mn') := tree_counts curlen nextlen' in
          sbs_ok PBL s cs
          /\ send_tree_ok PBL f (sbs_run s cs) t mc (n + 1) curlen nextlen' 0 mx' mn'
      else True
  end.

