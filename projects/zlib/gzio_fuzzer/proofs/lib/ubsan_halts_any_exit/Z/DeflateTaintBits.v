(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateTaintBits.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_DeflateTaintBits () := KReplay.lz_vm "##toI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4bool00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit1Z<DeflateState=d!s3%_state!t&d?!t&&TaintRel3REL!s{uINV00C56Stdlib6ZArith6BinInt1Z2leK!v~?1C!v^n>ds_pending_out!tc<3add!tFo:!tF,!s}b5Trees8bi_flush!stb6ZIface7arr_len!w1{buf!|425Logic3and!y1@t!s]82or!},4!s@&eq00C!z~q5iv_bl!zb@2!sD=8positive!sKI3C!uM76eq_in!zPc@!uO/BitsC!y\'!wo+le!wS<>pow_pos_nonneg!|I=pow!wb84True!x\>:pow!t'&K!#6Q;list02I4!sj&9micromega:ZM!s1';!t#%!v?$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol01!z}@3!vBN1!wbB1I!sFA!wV76VarMap1t!tX8!sD,!xf7!sD,!t$75Tauto8GFormula08I!vpC7!sQ'0C!su;5eKind!u^=uni!t\?4kind!xJ8!t|35!sJF4K!uHL1!y<>5PExpr!{hF3Op203!#4yF!y@>!v@$!uxG3!sj<6option!u$8!sl36!uLI!v>F!sIF3!t;I5!spE7!}k>N02!z^<8B!uo&!sH6!~5-CZ!sT$Checker_soundK!#7_62eq!x;?bool01!t:A=!t:0!sR6!}}&4fi!tS:3and!#D:c!#;H32Bx!syb9!sy&Lz=!#<9/!txs<!#=B'rel!t'tINV_!#E%i?FlushBlockModel:k!t$+!#Lxn5cstrm!#Csc!sz07ds_strm!uxteep!t$h!x#4A!t%%!#LA-!z6|!#J>d!#H$27r_clea!s}s5!s{%!#Go:sym!t?r?!t?$_eq_fieldT!tI88!#I:$_r!#G`<eqb!sC=ltb!{Ro<cs_avail!yKf!#PT%6wrap32!tto;set!#6Pi!s~08set!}Gg!s{0?!t{-!vtf!#ST0cset!wwl!t%6tota!t%t7cs_emi!yvj9arr_slice!znn64!|ds!vh,!~&<sub!#6Iriv_a!x+e!s}7pend!uA<8ltb_spec!#L};8BoolSpec!#UQ=3min!t1=min!t1$!#P&?1!sf=eq!tqB7reflect00!#7`73no!vvs9aeq!{1h!t#34r_pb!#M%E7!#ZA75False!#RY,!vj&:!s,%_dec;Z_lt_le_d!vo46Specif7sum!#ip$!#Jl8or!#Jl3!s@,2!}Dret_out_rev!uJ+5Lists4List:rev_ap!{H$!tFn:cs!tD+!s}a!#Bm38rel_upd3!yNrCrel_!#:^p!#A\3!t12!t,r<!t,'!#=me!#9g&!#@_$_i!#ePsAINV_!#P>~s;rel!t&'".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition Bx (B : Z -> Prop) (lo hi : Z) : Z -> Prop := fun i => B i \/ lo <= i < hi.

Lemma rel_Bx_merge W C B bnd ms pm s1 s2 lo mid hi :
  REL W C (Bx (Bx B lo mid) mid hi) bnd ms pm s1 s2 -> lo <= mid <= hi -> REL W C (Bx B lo hi) bnd ms pm s1 s2.
Proof.
  intros R H. eapply rel_weaken; [exact R|intros i X; exact X| |lia].
  intros i. unfold Bx. intros [X|X]; [left; left; exact X|].
  destruct (Z_lt_le_dec i mid); [left; right; lia | right; lia].
Qed.
Lemma rel_Bx_same W C B bnd ms pm s1 s2 lo :
  REL W C B bnd ms pm s1 s2 -> REL W C (Bx B lo lo) bnd ms pm s1 s2.
Proof. intros R. eapply rel_weaken; [exact R|intros i X; exact X| |lia]. unfold Bx. intros i [X|X]; [exact X|lia]. Qed.

Section RelFacts.
  Variable W : Z -> Prop.
Variable C : Z -> Prop.
Variable B : Z -> Prop.
Variable bnd : Z.
Variable ms : bool.
Variable pm : bool.
Variable s1 : deflate_state.
Variable s2 : deflate_state.
  Hypothesis R : REL W C B bnd ms pm s1 s2.
  Let EC := r_clean _ _ _ _ _ _ _ _ R.
  Lemma rel_pending : ds_pending s2 = ds_pending s1. Proof. symmetry. apply (clean_eq_fieldT ds_pending _ _ EC). reflexivity. Qed.
  Lemma rel_pending_out : ds_pending_out s2 = ds_pending_out s1. Proof. symmetry. apply (clean_eq_fieldT ds_pending_out _ _ EC). reflexivity. Qed.
  Lemma rel_bi_buf : ds_bi_buf s2 = ds_bi_buf s1. Proof. symmetry. apply (clean_eq_fieldT ds_bi_buf _ _ EC). reflexivity. Qed.
  Lemma rel_bi_valid : ds_bi_valid s2 = ds_bi_valid s1. Proof. symmetry. apply (clean_eq_fieldT ds_bi_valid _ _ EC). reflexivity. Qed.
  Lemma rel_sym_next : ds_sym_next s2 = ds_sym_next s1. Proof. symmetry. apply (clean_eq_fieldT ds_sym_next _ _ EC). reflexivity. Qed.
  Lemma rel_lbs : ds_lit_bufsize s2 = ds_lit_bufsize s1. Proof. symmetry. apply (clean_eq_fieldT ds_lit_bufsize _ _ EC). reflexivity. Qed.
  Lemma rel_strm : ds_strm s2 = ds_strm s1. Proof. symmetry. apply (clean_eq_fieldT ds_strm _ _ EC). reflexivity. Qed.
  Lemma rel_level : ds_level s2 = ds_level s1. Proof. symmetry. apply (clean_eq_fieldT ds_level _ _ EC). reflexivity. Qed.
  Lemma rel_strstart : ds_strstart s2 = ds_strstart s1. Proof. symmetry. apply (clean_eq_fieldT ds_strstart _ _ EC). reflexivity. Qed.
  Lemma rel_lookahead : ds_lookahead s2 = ds_lookahead s1. Proof. symmetry. apply (clean_eq_fieldT ds_lookahead _ _ EC). reflexivity. Qed.

  Lemma rel_wrap : ds_wrap s2 = ds_wrap s1. Proof. symmetry. apply (clean_eq_fieldT ds_wrap _ _ EC). reflexivity. Qed.

  Lemma rel_block_start : ds_block_start s2 = ds_block_start s1. Proof. symmetry. apply (clean_eq_fieldT ds_block_start _ _ EC). reflexivity. Qed.
  Lemma rel_match_length : ds_match_length s2 = ds_match_length s1. Proof. symmetry. apply (clean_eq_fieldT ds_match_length _ _ EC). reflexivity. Qed.
  Lemma rel_prev_length : ds_prev_length s2 = ds_prev_length s1. Proof. symmetry. apply (clean_eq_fieldT ds_prev_length _ _ EC). reflexivity. Qed.
  Lemma rel_insert : ds_insert s2 = ds_insert s1. Proof. symmetry. apply (clean_eq_fieldT ds_insert _ _ EC). reflexivity. Qed.
  Lemma rel_match_available : ds_match_available s2 = ds_match_available s1. Proof. symmetry. apply (clean_eq_fieldT ds_match_available _ _ EC). reflexivity. Qed.
End RelFacts.

Lemma put_byte_pending s c : ds_pending (put_byte s c) = ds_pending s + 1.
Proof. reflexivity. Qed.
Lemma put_short_pending s w : ds_pending (put_short s w) = ds_pending s + 2.
Proof. unfold put_short. rewrite !put_byte_pending. lia. Qed.
Lemma bi_valid_put_byte s c : ds_bi_valid (put_byte s c) = ds_bi_valid s. Proof. reflexivity. Qed.
Lemma bi_buf_put_byte s c : ds_bi_buf (put_byte s c) = ds_bi_buf s. Proof. reflexivity. Qed.
Lemma bi_valid_put_short s w : ds_bi_valid (put_short s w) = ds_bi_valid s. Proof. reflexivity. Qed.
Lemma bi_buf_put_short s w : ds_bi_buf (put_short s w) = ds_bi_buf s. Proof. reflexivity. Qed.

Lemma INV_put_byte s c : INV s -> INV (put_byte s c).
Proof.
  intros I. pose proof (iv_pend s I). unfold put_byte. apply INV_set_pending; [dsr; lia|dsr; lia|].
  destruct I; constructor; dsr; try assumption. rewrite arr_len_set. assumption.
Qed.
Lemma INV_put_short s w : INV s -> INV (put_short s w).
Proof. intros I. unfold put_short. apply INV_put_byte, INV_put_byte, I. Qed.

Lemma put_byte_rel W C B bnd ms pm s1 s2 c :
  REL W C B bnd ms pm s1 s2 ->
  REL W C (Bx B (ds_pending s1) (ds_pending (put_byte s1 c))) bnd ms pm (put_byte s1 c) (put_byte s2 c).
Proof.
  intros R. rewrite put_byte_pending. pose proof (rel_pending _ _ _ _ _ _ _ _ R) as Ep.
  unfold put_byte. dsr. rewrite Ep. apply rel_set_pending.
  eapply rel_set_pending_buf; [exact R|].
  eapply aeq_mono; [exact (aeq_set B _ _ (ds_pending s1) (wrap8 c) (r_pb _ _ _ _ _ _ _ _ R))|].
  unfold Bx. intros i [X|X]; [left; exact X|right; lia].
Qed.

Lemma put_short_rel W C B bnd ms pm s1 s2 w :
  REL W C B bnd ms pm s1 s2 ->
  REL W C (Bx B (ds_pending s1) (ds_pending (put_short s1 w))) bnd ms pm (put_short s1 w) (put_short s2 w).
Proof.
  intros R. rewrite put_short_pending. unfold put_short.
  pose proof (put_byte_rel _ _ _ _ _ _ _ _ (Z.land w 255) R) as R1.
  pose proof (put_byte_rel _ _ _ _ _ _ _ _ (Z.shiftr (wrap16 w) 8) R1) as R2.
  rewrite !put_byte_pending in R2. apply (rel_Bx_merge _ _ _ _ _ _ _ _ _ (ds_pending s1 + 1)); [|lia].
  replace (ds_pending s1 + 2) with (ds_pending s1 + 1 + 1) by lia. exact R2.
Qed.

Ltac bnorm := dsr; rewrite ?bi_valid_put_short, ?bi_buf_put_short, ?bi_valid_put_byte, ?bi_buf_put_byte,
                           ?put_short_pending, ?put_byte_pending in *; dsr.

Lemma send_bits_pending s v l :
  ds_pending (send_bits s v l) = (if Z.ltb (Buf_size - l) (ds_bi_valid s) then ds_pending s + 2 else ds_pending s).
Proof. unfold send_bits. destruct (Z.ltb _ _); bnorm; reflexivity. Qed.

Lemma send_bits_rel W C B bnd ms pm s1 s2 v l :
  REL W C B bnd ms pm s1 s2 ->
  REL W C (Bx B (ds_pending s1) (ds_pending (send_bits s1 v l))) bnd ms pm (send_bits s1 v l) (send_bits s2 v l).
Proof.
  intros R. pose proof (rel_bi_valid _ _ _ _ _ _ _ _ R) as Ev. pose proof (rel_bi_buf _ _ _ _ _ _ _ _ R) as Eb.
  rewrite send_bits_pending. unfold send_bits. rewrite Ev, Eb.
  destruct (Z.ltb (Buf_size - l) (ds_bi_valid s1)); bnorm; rewrite ?Ev, ?Eb.
  - apply rel_set_bi_valid. apply rel_set_bi_buf.
    match goal with |- REL _ _ _ _ _ _ (put_short (set_bi_buf s1 ?x) _) _ =>
      pose proof (put_short_rel _ _ _ _ _ _ _ _ x (rel_set_bi_buf _ _ _ _ _ _ _ _ x R)) as R1 end.
    rewrite put_short_pending in R1. dsr. exact R1.
  - apply rel_Bx_same. apply rel_set_bi_valid. apply rel_set_bi_buf. exact R.
Qed.

Lemma bi_flush_pending s :
  ds_pending (bi_flush s) = (if Z.eqb (ds_bi_valid s) 16 then ds_pending s + 2 else if Z.leb 8 (ds_bi_valid s) then ds_pending s + 1 else ds_pending s).
Proof. unfold bi_flush. destruct (Z.eqb _ _); [|destruct (Z.leb _ _)]; bnorm; reflexivity. Qed.
Lemma bi_flush_pending_le s : ds_pending s <= ds_pending (bi_flush s) <= ds_pending s + 2.
Proof. rewrite bi_flush_pending. destruct (Z.eqb _ _); [|destruct (Z.leb _ _)]; lia. Qed.
Lemma INV_bi_flush s : INV s -> INV (bi_flush s).
Proof. intros I. unfold bi_flush. destruct (Z.eqb _ _); [|destruct (Z.leb _ _)]; repeat first [apply INV_set_bi_valid | apply INV_set_bi_buf | apply INV_put_short | apply INV_put_byte]; exact I. Qed.
Lemma bi_flush_rel W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 ->
  REL W C (Bx B (ds_pending s1) (ds_pending (bi_flush s1))) bnd ms pm (bi_flush s1) (bi_flush s2).
Proof.
  intros R. pose proof (rel_bi_valid _ _ _ _ _ _ _ _ R) as Ev. pose proof (rel_bi_buf _ _ _ _ _ _ _ _ R) as Eb.
  rewrite bi_flush_pending. unfold bi_flush. rewrite Ev, Eb.
  destruct (Z.eqb (ds_bi_valid s1) 16); [|destruct (Z.leb 8 (ds_bi_valid s1))]; bnorm; rewrite ?Ev, ?Eb.
  - apply rel_set_bi_valid. apply rel_set_bi_buf. pose proof (put_short_rel _ _ _ _ _ _ _ _ (ds_bi_buf s1) R) as R1. rewrite put_short_pending in R1. exact R1.
  - apply rel_set_bi_valid. apply rel_set_bi_buf. pose proof (put_byte_rel _ _ _ _ _ _ _ _ (ds_bi_buf s1) R) as R1. rewrite put_byte_pending in R1. exact R1.
  - apply rel_Bx_same. exact R.
Qed.

Lemma bi_windup_pending s :
  ds_pending (bi_windup s) = (if Z.ltb 8 (ds_bi_valid s) then ds_pending s + 2 else if Z.ltb 0 (ds_bi_valid s) then ds_pending s + 1 else ds_pending s).
Proof. unfold bi_windup. destruct (Z.ltb 8 _); [|destruct (Z.ltb 0 _)]; bnorm; reflexivity. Qed.

Lemma bi_windup_rel W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 ->
  REL W C (Bx B (ds_pending s1) (ds_pending (bi_windup s1))) bnd ms pm (bi_windup s1) (bi_windup s2).
Proof.
  intros R. pose proof (rel_bi_valid _ _ _ _ _ _ _ _ R) as Ev. pose proof (rel_bi_buf _ _ _ _ _ _ _ _ R) as Eb.
  rewrite bi_windup_pending. unfold bi_windup. rewrite Ev, Eb.
  destruct (Z.ltb 8 (ds_bi_valid s1)); [|destruct (Z.ltb 0 (ds_bi_valid s1))]; bnorm; rewrite ?Ev, ?Eb.
  - apply rel_set_bi_valid. apply rel_set_bi_buf. pose proof (put_short_rel _ _ _ _ _ _ _ _ (ds_bi_buf s1) R) as R1. rewrite put_short_pending in R1. exact R1.
  - apply rel_set_bi_valid. apply rel_set_bi_buf. pose proof (put_byte_rel _ _ _ _ _ _ _ _ (ds_bi_buf s1) R) as R1. rewrite put_byte_pending in R1. exact R1.
  - apply rel_Bx_same. apply rel_set_bi_valid. apply rel_set_bi_buf. exact R.
Qed.

Lemma arr_slice_length' (a : arr) ofs n : 0 <= n -> zlength (arr_slice a ofs n) = n.
Proof. intros Hn. rewrite arr_slice_length; lia. Qed.
Lemma zlength_rev_append {A} (l r : list A) : zlength (List.rev_append l r) = zlength l + zlength r.
Proof. rewrite List.rev_append_rev, zlength_app. unfold zlength. rewrite List.length_rev. lia. Qed.

Definition lzv (s : deflate_state) :=
  (ds_status s, ds_pending_buf_size s, ds_pending_out s, ds_wrap s, ds_gzhead s, ds_gzindex s, ds_method s, ds_last_flush s,
   (ds_w_size s, ds_w_bits s, ds_w_mask s, ds_window s, ds_window_size s, ds_prev s, ds_head s, ds_ins_h s,
   (ds_hash_size s, ds_hash_bits s, ds_hash_mask s, ds_hash_shift s, ds_block_start s, ds_match_length s, ds_prev_match s, ds_match_available s,
   (ds_strstart s, ds_match_start s, ds_lookahead s, ds_prev_length s, ds_max_chain_length s, ds_max_lazy_match s, ds_level s, ds_strategy s,
   (ds_good_match s, ds_nice_match s, ds_lit_bufsize s, ds_sym_end s, ds_insert s, ds_high_water s,
   (ds_self_blk s, ds_window_blk s, ds_prev_blk s, ds_head_blk s, ds_pending_buf_blk s)))))).

Lemma keeps_lzv : keeps lzv true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.
Lemma keeps_pending_out : keeps ds_pending_out true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Lemma lzv_fields a b : lzv b = lzv a ->
  ds_status b = ds_status a /\ ds_pending_buf_size b = ds_pending_buf_size a /\ ds_pending_out b = ds_pending_out a /\ ds_wrap b = ds_wrap a /\ ds_gzhead b = ds_gzhead a /\ ds_gzindex b = ds_gzindex a /\ ds_method b = ds_method a /\ ds_last_flush b = ds_last_flush a /\ ds_w_size b = ds_w_size a /\ ds_w_bits b = ds_w_bits a /\ ds_w_mask b = ds_w_mask a /\ ds_window b = ds_window a /\ ds_window_size b = ds_window_size a /\ ds_prev b = ds_prev a /\ ds_head b = ds_head a /\ ds_ins_h b = ds_ins_h a /\ ds_hash_size b = ds_hash_size a /\ ds_hash_bits b = ds_hash_bits a /\ ds_hash_mask b = ds_hash_mask a /\ ds_hash_shift b = ds_hash_shift a /\ ds_block_start b = ds_block_start a /\ ds_match_length b = ds_match_length a /\ ds_prev_match b = ds_prev_match a /\ ds_match_available b = ds_match_available a /\ ds_strstart b = ds_strstart a /\ ds_match_start b = ds_match_start a /\ ds_lookahead b = ds_lookahead a /\ ds_prev_length b = ds_prev_length a /\ ds_max_chain_length b = ds_max_chain_length a /\ ds_max_lazy_match b = ds_max_lazy_match a /\ ds_level b = ds_level a /\ ds_strategy b = ds_strategy a /\ ds_good_match b = ds_good_match a /\ ds_nice_match b = ds_nice_match a /\ ds_lit_bufsize b = ds_lit_bufsize a /\ ds_sym_end b = ds_sym_end a /\ ds_insert b = ds_insert a /\ ds_high_water b = ds_high_water a /\ ds_self_blk b = ds_self_blk a /\ ds_window_blk b = ds_window_blk a /\ ds_prev_blk b = ds_prev_blk a /\ ds_head_blk b = ds_head_blk a /\ ds_pending_buf_blk b = ds_pending_buf_blk a.
Proof.
  intros E. unfold lzv in E.
  repeat match goal with H : (_, _) = (_, _) |- _ => apply pair_equal_spec in H; destruct H as [H ?] end.
  repeat split; assumption.
Qed.

Ltac lzv_rw E :=
  let H := fresh in pose proof (lzv_fields _ _ E) as H;
  repeat match type of H with _ /\ _ => let H1 := fresh in destruct H as [H1 H]; rewrite ?H1 in *; clear H1 end;
  rewrite ?H in *; clear H.

Lemma bi_flush_len s : arr_len (ds_pending_buf (bi_flush s)) = arr_len (ds_pending_buf s).
Proof. unfold bi_flush, put_short, put_byte. destruct (Z.eqb _ _); [|destruct (Z.leb _ _)]; dsr; rewrite ?arr_len_set; reflexivity. Qed.

Lemma flush_pending_shape s : 0 <= cs_avail_out (ds_strm s) -> 0 <= ds_pending s -> ds_pending s + 2 < 2 ^ 32 ->
  let s' := bi_flush s in
  let len := Z.min (cs_avail_out (ds_strm s)) (ds_pending s') in
  exists po st,
    flush_pending s = set_pending_out (set_pending (set_strm s' st) (ds_pending s' - len)) po
    /\ cs_input st = cs_input (ds_strm s) /\ cs_next_in st = cs_next_in (ds_strm s) /\ cs_avail_in st = cs_avail_in (ds_strm s)
    /\ cs_avail_out st = cs_avail_out (ds_strm s) - len
    /\ zlength (cs_out_rev st) = zlength (cs_out_rev (ds_strm s)) + len
    /\ 0 <= len <= ds_pending s'
    /\ ((ds_pending s' - len = 0 /\ po = 0) \/ (ds_pending s' - len <> 0 /\ len = cs_avail_out (ds_strm s) /\ po = ds_pending_out s + len) \/ (len = 0 /\ po = ds_pending_out s))
    /\ (len <> 0 -> cs_out_rev st = List.rev_append (arr_slice (ds_pending_buf s') (ds_pending_out s) len) (cs_out_rev (ds_strm s))).
Proof.
  intros A0 P0 P32. pose proof (bi_flush_pending_le s) as Hp1.
  cbv zeta. unfold flush_pending, tr_flush_bits.
  pose proof (k_bi_flush ds_strm true true keeps_strm eq_refl s) as Est.
  pose proof (k_bi_flush ds_pending_out true true keeps_pending_out eq_refl s) as Epo.
  set (s' := bi_flush s) in *. clearbody s'. rewrite Est, Epo. set (p1 := ds_pending s') in *.
  rewrite (wrap32_id p1) by lia.
  set (len := if cs_avail_out (ds_strm s) <? p1 then cs_avail_out (ds_strm s) else p1).
  assert (Hlen : len = Z.min (cs_avail_out (ds_strm s)) p1) by (subst len; destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) p1); lia).
  clearbody len. rewrite <- Hlen.
  destruct (Z.eqb_spec len 0) as [L0|L0].
  - exists (ds_pending_out s), (ds_strm s). rewrite L0, Z.sub_0_r.
    split; [subst p1; rewrite <- Est, <- Epo; destruct s'; reflexivity|].
    repeat match goal with |- _ /\ _ => split end; try reflexivity; try lia. all: intros X; exfalso; exact (X eq_refl).
  - unfold cs_emit. dsr. subst p1. destruct (Z.eqb_spec (ds_pending s' - len) 0) as [Z0|Z0]; dsr.
    + eexists 0, _. split; [destruct s'; reflexivity|]. dsr. rewrite zlength_rev_append, arr_slice_length' by lia.
      repeat match goal with |- _ /\ _ => split end; try reflexivity; try lia. all: intros _; reflexivity.
    + eexists (ds_pending_out s + len), _. split; [destruct s'; reflexivity|]. dsr. rewrite zlength_rev_append, arr_slice_length' by lia.
      repeat match goal with |- _ /\ _ => split end; try reflexivity; try lia. all: intros _; reflexivity.
Qed.

Lemma INV_upd3 s st p po :
  INV s -> 0 <= cs_avail_in st -> 0 <= cs_avail_out st -> 0 <= p -> (p = 0 -> po = 0) ->
  INV (set_pending_out (set_pending (set_strm s st) p) po).
Proof. intros I A1 A2 P1 P2. destruct I; constructor; dsr; solve [assumption | lia]. Qed.

Lemma INV_flush_pending s : INV s -> ds_pending s + 2 < 2 ^ 32 -> INV (flush_pending s).
Proof.
  intros I P32. pose proof (iv_aout s I) as A0. pose proof (iv_pend s I) as P0. pose proof (iv_ain s I) as AI.
  pose proof (flush_pending_shape s A0 P0 P32) as SH. cbv zeta in SH. destruct SH as (po & st & E & Ei & En & Ea & Eo & El & Hlen & Hpo & _).
  rewrite E. pose proof (INV_bi_flush s I) as I'. pose proof (bi_flush_pending_le s) as BL. pose proof (iv_po s I) as PO.
  set (s' := bi_flush s) in *. clearbody s'.
  apply INV_upd3; [exact I'|rewrite Ea; exact AI|rewrite Eo; lia|lia|intros Hp; lia].
Qed.

Lemma rel_upd3 W C B bnd ms pm s1 s2 st p po :
  REL W C B bnd ms pm s1 s2 ->
  REL W C B bnd ms pm (set_pending_out (set_pending (set_strm s1 st) p) po) (set_pending_out (set_pending (set_strm s2 st) p) po).
Proof. intros R. apply rel_set_pending_out, rel_set_pending, rel_set_strm, R. Qed.

Lemma flush_pending_rel W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
  0 <= ds_pending_out s1 -> ds_pending_out s1 + ds_pending (bi_flush s1) <= arr_len (ds_pending_buf s1) ->
  (forall i, ds_pending_out s1 <= i < ds_pending_out s1 + ds_pending s1 -> B i) ->
  (ds_pending_out s1 = 0 \/ ds_pending (bi_flush s1) = ds_pending s1) ->
  REL W C (Bx B (ds_pending s1) (ds_pending (bi_flush s1))) bnd ms pm (flush_pending s1) (flush_pending s2)
  /\ INV (flush_pending s1) /\ INV (flush_pending s2).
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflateTaintBits ()) [] "#%l9p%1p%2p%3p%4p%5p'2g0000S10p-0pB1000Q!s2=g000NS11Q11g000nS12Q12g002JS13f7f6f5f4f3f2f1f0O8g003_S14f2O1Q!s,%g0054S15g005PS16g005nS17f4O1O2Q!s?$7IS18Q17f5!sV$7fS19g009=S1:f5O1O1O2g00:KS1;!td%;YS1<!sA$2O2!s9%=4S1=Q15Q17f7O1f0!sZ$=OS1>f0Q!t-%7O1Q19f7!s^%O2f<f1O1!ue%i201ipB112!st$kS1?g00>ES1@Q10!sd+6O3Q!s8&9Q1:!sr$!s{+3!tB$>_f8f5O2!sN';!s+$<f8!u>&@4S1Ag00@RS1BQ!s%Og00A7S1CO1O1S1DO1S1E!s2%F!vD$!s$6S1GO3g00A\S1H!t]09!wG%0!vR$!v=$:!u@$Q1:f:!sa%IO2f0O2i211zpB0121f3Q1Gf0O6!s\,9!s\+9!wq%Q1G!u^$B8S1J!s{%!w_%9!s3%I!xf$Q1I!sg$!s;&A!uX$!uP&K!we%g00C\Q1K!sD$FO1S1LO2S1MQ1>Q16Q1K!so&6Q1LO2!s<%g00DD!sZ$!sR$NO2!xM%!s+%S1O!sX'KO2S1Pg00DaS1Qg00E=!s]%f1O3pB0!y%$22Ha!uo$2S1RQ1PQ1Q!sf'!t$/!sF$Sp-0!vm$!|H&EaS1Tg00FAS1Ug00FmS1Vg00GYS1W!sI%HBS1X!s1&kS1YQ!s%'g00IJS1Z!v,%[O1S1\O1S1]O2S1^Q!sf'IiS1_!s1%JR!s-%K3!vd%2S1`Q!t'$Q1\O2S1aO3S1b!sa%!s?'[O2S1c!s4'ZO2S1dO3O3!yH$KQS1eO2Q1TQ1UQ1V!sa'!sj+c!ss1YQ!t~$2S1fQ1dO3S1gO3S1hO3Q1e!x;$L=S1iQ1U!|8$3g00L]S1j!s7$g00M=S1k!u;%M[S1lQ10f2O2S1mf1Q!s5%3O2S1nO4S1og00N9S1pQ10!sd$NWS1qg00O;S1r!s;'OfS1sg00PES1tQ1tg00PeS1ug00QES1vQ!sQ&Q1sQ!sG$Q!sB%iS1w!sB:RMS1x!tt%S8S1y!uq$CO2S1zg00S[S1{Q!s<$g00TBS1|!wU+}O4g00TgS1~O7g00UGS20!t47f5O6S21!sK%kS22Q1tO1Q1q!ta:VMS23!sB7Q!u<9Q!u7$!tt%!}++2S24g00W1S25g00WXS26!sF$6O2S27O4Q1~O7S28!s{B}Q25Q1z!sV&O7Q!u5A!st@g00X;S29Q10Q24Q1}O3Q1{Q!tg&GO2S2:!t7&!t5_Q27!s}$4!u[+;!su,!s^@!th$1z!t`'KO2S2<!{@$X^S2=g00YE!sO$<g00YhQ1FO1O3S2>!v='8!s$%g00ZF!t7,uO2S2?g00Zhf0f2g00[ZS2@!#<t$\4S2AO2S2BQ1!s9'Tf!|9$Q2AO3dg00]!#9o$6f1O3O4S2Ci234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8i294__p!sP%9!#5X-!#8C$!tg%f3O2Q1?!#;W$f2Q16O3S2D!s6&3!tu$!#7q$8f3f4!#99%!#6h$!s5%>Q18f4!#8A%!#7{1!s+2126!s+$7!s+$8!s+$9f!#;,$9Q1:f>O1O1S2E!#9u%>O1!s~$O2Q2EQ17!s7%!s>$f3f6f4f9O8i2:7__arith!vA$:i2;6__sat3!s6$;i2<!s6%4!s6$<!u%%Q19f;!t-&!u-$g00]_S2FQ13fBfAg00^:S2Gf@Q19f<O!#<8&<O1!y@%Hf?f>f=g00_MS2I!sI$2If;O1O8!w$$4Q!s<%O1S2J!s5&;!s5%K!t=$`dfBfAf@!so%f<f;f:O9!tN&Q!t/'!tC&Q1:!t&%g00bAf=f:O2S2LQ14Q1:f=!s~%MQ2LQ2MQ1Jf?O!#=s,?!u5+?!sO%N!x2%2N!v$&?!w0+!th$c^S2Og00e8S2Pg00fLS2QQ2AQ2Ag00g`Q2Bf@O7Q1@Q2PQ2QQ1:f@O1O1Q2Q!s/$3Q2O!z$$7!s\+i:Q2BfA!s\%!sA%1:fA!s\$17!s/$3g00j\fBO1!#C#1Q1:fB!#@Q&!#A\&B!#5r$RO3Q1:fCO1Q12!s0,g00l9S2SfKfJQ2GfIQ19fE!yV%!x0$fHfGfFf1f0f8O9!t?$2g00mPS2Tf!uA$Tf0!tc&neS2U!ua%f2!u\%1O1g00oAS2V!s?'f1f0Q12Q2!v4&!se$2i2=1s!};$=O6O4!vR+!t2%!sv$O3g010`S2W!sA&3O1Q2PQ13fNfMQ2GfLQ19fH!u4%4!u4$KfJfIQ1!ua%11>S2X!s4$0g011[S2Yg0128S2ZQ2Q!sY$1S2[g013QS2\!sm'1S2]O2Q2[Q2]n010!s#$20000S2^Q16O2f4!t2%Q2XQ19g014^S2_g0166S2`g017KS2af4!#EH%4O1Q2^!y\%18gS2bg01:BS2cg01;]S2d!t]&g01=1S2e!x:&4!xs%!se&4O2S2fg01>AS2gQ18g01?NS2hQ2f!t/'!xj$ig01@gS2jQ2ZQ2i!tK+O2S2kQ2jQ19Q2k!s=+S2lO1!uM$Q2aQ2l!s1&l!uq-101!v#01!uu-1Q10Q2YQ2Zf0O1Q!ve%3!ve%mO2!s>+m!vi3n!vi%3!vi/Q2_Q2`Q2af3!vZ&!xc$n!#5D$bQ2cQ2df0Q!vA+3!vA%!sL&!vA$oQ!v<$Q2hQ2o!sd'!v7$pQ!v2&p!s{+O2S2q!v2'q!s=+S2r!v2/r!s1&r!v2?O8i2>1c!{;$>Q2U!tp$!v%$Q19!|/%V!s:'f2f!uk%!#NX%!{{%!{v%S2s!{y'!sB%2!sh%3!#3H$!#FA$!zh$!s0$3fOfNQ2GfMQ19fI!sR%5!{t$L!~E$!wq7Q2Q!#Q_$S2t!wy&!s5&uO2Q2tQ2u!wu3v!wu%5!wu9!#Ms&5O1Q2v!wu0!t:&!wz,5!wz%!sQ&!wz$w!wz-w!si'!wz$x!wz'x!t$+O2S2y!wz'y!s=+S2z!wz/z!s1&z!{-StQ2\!wV%!s2,!v'3{!~e6!v',!~V0{!v'A!~B/{!v'%|!v'-|!si'!v'$}!v''}!t$+O2S2~!v''~!s=+S30!v'-3!#G>$Q30!{#A!#S:$!zz'7!tk'3!zz,7!#Y5$!zz-7!zz/!zw/7!}S'4!zw/!xf%!zw%PfOQ2GfNQ19fJ!zw%6O1O3S31fMfLfK!zz<6!zk$32!zz&!s5&3O2Q32Q33!wu234!#J5$35f6!wx96!wx&6O1Q34!wx46!wx/6!uL%!sQ&4O2S36!wx,3!si+1O2S37!wx&37!t$+O2S38!wx&38!s=+S39!wx/9!wx&9!z}F35!}M?f0!uID5O1!sL%!uD$:!uD-:!uD0;!uD';!uD0<!uD'<!uD-=!uD/=!uD&=!z>I!#>0&IO!#>0&PfOQ!y+@f0O1Q!xp$!s2+!xt3>!xt&?!xtH>O2S3@!#9m9!xr/>!vT%A!vT-A!sg&!vT%B!vT'B!s='!v?$C!vT'C!s=+S3D!vT/D!vT&D!xrG?!xr=!u=<5!u=5E!u=-E!u=0F!u='F!u=0G!u='G!u=-H!u=/H!u=&H!xkF>!#3-+I!#3-/!~qDJ!~b%I!xs%!s-$!xo3J!xo&K!xo?f0Q3JO2S3L!|@2J!~c2!sO%!vS$M!vS-MO1!sg$!vS%N!vS'N!s='!v>$O!vS'O!s=+S3P!vS/P!vS&P!xjGK!xj>!u=@5!u=0Q!u=-Q!u=0R!u='R!u=0S!u='S!u=-T!u=/T!u=&T!~WGg01ADfIfF!#dV'!xI%I!#LS$g01B[fJf!#Sq'!#9-%O2!#AL+7!yK+RfQQ2GfPQ19fL!#9S$8O1O3fOfNfM!y]<L!y]%Uf0O2Q3Uf0!y[3V!y[&Wf8!w:98!#3L%LO1Q3VO2S3X!wI2L!wI/8!}:%!sT&!wN$Y!wN-Y!sl&!wN%Z!wN'Z!s='!w9$[!wN'[!s=+S3\!wN/\!wN&\!yeGWf7!uQ97Q!uBA7!uB5]!uB-]!uB0^!uB'^!uB0_!uB'_!uB-`!uB/`!uB&`!#9CG!xN2K!xN%a!yC&O2Q!s2+!xX1!#PC$D2Q3U!yR'2g01DTS3bQ1>!s=/!#VN%8O1Q3UO2Q2Y!sD/O3!tL,M!#U/$9!#o3&1Q!ss%!sD%N!tj%cQ!#m{$!t#+:O1Q3cO!#qW'1Q10f1!s[&P!s[%dQ!#Z/$!u;1g01E8S3eQ!sF+O2S3fO3f1!tE,O!sh%gQ!#[C$!u]$EUS3h!s\1iQ1?Q1=!ur$!s>,!tb&3fQ3d!#^T$!#YU&<O1Q3d!sH/!sZ&3!xB%jQ3e!tP&Q!tP%kQ19f=!t<%l!u`$MQ1OQ1RQ1Sp-0!#`<0!#lT1_!s+$`Q1cO3S3mQ1d!#l6%Q!#l1'S3nQ!#l,%Q1k!sV$!s+%nf2g01F7S3oQ10O1O4f1Q!s2+Q!#k{%!#f%:!#iB:!#kt7Q2!#ezB4!#h_/S3pO7!sr;!#jMFDO2S3qQ1{!sz,Q!#l596O6S3r!#i{bQ1zQ2=Q3q!#i`3!s[C5!#iI,3sO8O8Q2?Q2C!#g'$!#fw$!#fn$!#ff$!#f^$!#fV$!#fN$i2?4__p!#KS$?!yI4?Q1=f!#{U%f1f0O3S3t!zq'f2f0O2f!#GP$1>f1!#g'$!#g$$f3O3S3u!#f8F!s+$?f0!#gS&Q19!#`U$!}#,U!{U%v!sA'2S3w!s2&f3Q3vf4f5O7!#f6&@7!#f6$!ur%@i2A!s7&5!s7$Ai2B3z3!v>%Bi2C3H!s3&Ci2D1H!v&$Df!w=$5!~A&Q3gO2Q3iQ3jQ!|xD!|D;!|J'3!|9,f2Q!|Q~!|Q'!{]GEO2S3xQ2=!{]/1!|Y=3rQ3p!{ag1{Q3x!{a3!{4Y!{+>Q1>!zn&!#6q$f4Q3t!zx%5!zx&!zlS5!z@&Q3vO2S3y!z~+3vO!zS$!{0'!z\/!zQ%!zF%!z?%!z8%!z3,i2E1bn200212E!#:8%11000!s'$i2F2b0!sZ$F!s+$E!tE&0Q3e!#<30g01FUS3zf!#>H$g01G7S3{!~+'Q16O3S3|Q2X!sH&O2Q2X!#qs$!#<X${!}I,!sR$}Q13fWfVQ2Gf!t8$QO1!#9x&3S3~fTfSfR!#A@$f1f=!#AJ8=!#Cu%QO1f5O2S40!#AX1Q!#AX-=O1!sS,4S41O2S42!#AZ+42!sm%!~t$43!#AY%43!s<&2O2S44!#AX%44!s<'S45O!#AW+45!s1%45!#CsDf1f<!uN9<Q!u@A<!u@26O2S47!u@-7!u@/8!u@'8!u@/9!u@'9!u@,:!u@/:!u@&:!#Cq@f!#p%%f4!xI%4;fDi2G2L0!zG$Gf0O1g01GZS4<Q4;O!#]y$j!}}%41Q46g01H3Q3~!wj+!uW1g01IL!yB$!y,'f=f<fDO9Q3hQ!#@G-4=!#A],!s>,!#A;&lQ3k!#A]0=O1Q3k!sH/!zA'!v-%>!#A]+R!#Dl&>!t9%?Q!#7`0!s5$!#@|$!#7Y+l!|,$O2!#7&B!$#XE!#?|+4@!#52'4@!#50B!te$5Q16f0O2S4A!s3&!u9$B!#4M-f0Q17fVO1fQO2!#3g@Q4=Q4>Q!uy4!#6+$!#6/0!#D^@!$2''YQ1]O1S4CO1S4DO2S4EO3S4F!sX'd!sa4^O3S4G!s='aQ1f!$3S$!#EP'!tB1!sq54GQ1c!sX0!$35+!#<c>!xB$4O2S4H!#<m/5!#<m/!sY55O2S4I!sM0!#=H,!#Fis!#E=87O6!#=YG|Q1D!{N%JQ25!#<D+S4K!#=^<!tB:8O6S4L!tEA!t5%1}!$-j&!#>KDg01J`S4M!#>gW25Q!$3m'O6!#H@c5Q4JO!$2zk!#I45!sr]x!srK!#CuU!#LI%}!#LIA9O6S4N!tQ-4@!$4:&!#BxPi2H4__x4!s4$Hi2I4__x!sN%I!#C<-i2J4__p!$3<$J!#4D<?Q1=f5!#:\&f3!#8j%f6!s9+!#8W%Q3|g01KDS4O!$Ku&!#Ka%6O3!#6P%!~=$P!s3&7!#LG'7f6O2f<O!$3g&6!$3U?!#DaBH!s+$I!#Dm-!s+$J!#Ds'BO1Q!$/g$VO!$3q'!sA,!#:j$VO1O1S4QO2S4RQ1>Q4Q!sG&O2f3!s4&!sf$!s;$f:f4f5f9f;f<fFO>!#8l[!wH4!#8l64E!#7P&^!$D423mQ1g!#85&S4SQ1eO2S4T!si&!s/+!#9`+!#9W&4!#4|%UQ4S!#8>%S4V!s^'V!#8J-!#8NG6O2S4Wf4!#7s/4I!#8I97O2f7!sQ,S4X!#90-!#Na~!#Na3!#NV$!#3i'S4YQ!#7y>4N!#7^F!su+!#O'F!#7Y928!#7/a!#Z[$!#7/h!$E0%!$F3'!$H#%!yY$Z!t/g4ZQ25Q!$E$i!$DH&3q!$F2%!s}5!sfH24O3S4[!#7{/!#7PX!#7H$!#7@$i2K4__x!sF%Ki2L4__x!sN%L!#7\%!~x<!#Su&5!#[V,6f5!#7O&7!s9+3O3O2S4\O2Q2DQ!#7M13f8!$Y?&f5f7!s2+8Q1G!#7f%8f5f8O!$D9,8f6!}m$8!#7VkK!s+$L!#7b$f0Q4R!#6i%!$><&V!#Kr$!#7O%Rf:!#H_&!#6{$CfMfL!#6{C10Q1=Q4AQ1>f0f!#T8$!$G3&Q17fSO!#T\$!s8'!$B$&fS!#^e$?fX!#SZ%TO1f2O2S4]O!$BV,TO1Q4]O2Q1>Q4]Q19f@O!$]w&K!t5,!#t6%!$,P'!#KN$?fZQ18f!#Ge%^!s~/VO1Q4^!s~&^!#:+'O2!$-\%1Q!$\@%7fUO!#sm$!t:'BO1f0O!#>+$1fC!#LZ$6!sF,A!ui+!sh'V!sh&!$JV&1f0!tH$f0Q18f!v,$X!uL+]!$`E+!x&$!#R5$1fO!#M^$6!w91!v[$6Q19fW!sh+\!sh3!tX,W!tX&!$+Z%19fDO!$]l&!t6&MQ16f2!$^C+!t'$C!sL+!sr,X!sr%4A!s_&SQ16f3!s_&6!#ZW&Ka!sl%f7O2S4_Q19fYO!#n6$LHS4`!wG$!s=,!we&YO1Q4_!yd$!sI%!sj%8O2S4aQ19fZ!sS-ZO1Q4a!z7$f_!sP&9O2S4b!x`/[O1Q4bO2S4c!tB$bQ19fG!vS+0!s;,[!tn'hS4df`!sx&:O2S4eO1S4f!s{,\O1Q4e!y]&eQ!$E9$!#Tz$gf5Q4eQ3h!#A;%\!#A;$h!sK+S4!#pt,!s>-!#Us&e!s;/S4jQ4h!#VL0HO1Q4h!sW+4j!sT'!#VL%k!#VL+]!#VL&I!ss%!#g-5!z`'!#VR2!#?>$m!#faN!#8ME27Q1zO3S4mQ2=!#lz+!#JUY4@!#J':4O6!s|/!#@PU!#LG$4m!tp'!#<V@!uE%!uY'!#;$$n!#@<+!#:tN!#:F-!{g'0O2!#Z~$=Q4Bf!x|-!$4=$6!#6@$o!zO&o!s;&3!#5/&!#97=9!{h$f?fEO2Q19faO1f?f5f>O5!#8Q@O2O3i2M1l!u'$Mf0O1Q4cg01MBQ4fQ4gQ4iQ4kQ!z2?!s%/!#Hl:a!#HZ%S4p!#Gv%q!#Gv&q!#HV3^!s\-c!#ZC<UQ4p!#Z,5!#HaA4Hf6!#HW/!s=&W!s=/!#Hi34I!s\0!#H_~!#H_D!#SK+!#En@!#Eh-!$o%&!#3H$r!#ZF1s!#IK=!#Z'Br!#Z'R!u+Bz!}h$!},'S4t!#3]Y2;!#IyD=!#Iy+O7S4u!#KUY!#LdE!#\0,S4v!#J,`!sw$4r!v@+w!#5yB4t!sxBn!ym0!#I?-!#I=X!s+$K!#I#?!#H|&3f2!#;K&f5!#YM45f2!#YM%15f1Q!#5t$!#64%!#6A$>f3!#F9&!sX$7!#CF$!#IM&S4x!#I8&f9O3S4y!#CN%!#AW%!#TL$z!#6s%zf7!#6k5!#I6Z!$f['fM!#YE'a!#?0${O2f3fEQ4{!sE&f?!#7_&4f5f>f@fDO<!#7cA3!#7\+n200112=!#w\$12M!s'$!sN$=i2N3PO!#wc$Ni2O2HL!s2$Oi2P2P!ss%Pi2Q3Epo!s3$Q!#G`%f0O6i2R2PO!t7$R!$$&$!#J&&@O1Q!#I[$O3Q4dfY!#J&%UO1f3O2S4|O!#CH,UO1Q4|!w,&|Q!$&/&O2fNQ4|Q3hQ!$&E,!y5&3w!#B,+!$&c-4}Q3v!#B,&!#{G&Q4}!sH'!#_n%e!#]A-!u'$!#\OT!#[[$4CO2S4~!#:?,a!#:6'S5!#]+@hO3O3S51!#:c:51!#;#050!#:lNI!#\E2X!#:Z4W!#\>-!#:Z~4YQ!#9A?N!#9AF!#[fP!#7YD!#6kC!#6>-!#75U3q!#;G/!#F,_!#;C%[!#F,H[!#F,+1zQ1}O3!#7gv!#YnK4!#Yn/4!}V$4\!#7V-2O2S52!$/9$!#7Y$4xQ4!$-?&7!#j?$!#7C'f5f6O2S5!#84$Q53!s:%7!#G67!#YYd!#4U$F!#7O'!%-a$54O2f3f>Q54!sE'!#Qk$f8Q17!s/$4f7f9f=f5O=!#7VA2O3i2S2PE!vq$S!#7^'!$0<3Q2GfWQ!#Y_$Q!#Ym&8!#Z1%f1O2O4ei2T2Hk!sp$Ti2U1!s1%UO:O!$`#$!$%k&6Q4!$_|&!s9&!$+H'>O1Q17fRO1f6O4S55!sI+13fYfX!tU6O3fVfUfT!$,a8?!tt-7O2S56!$,o1S!tM/!uL$!sS'4O2S5!$,l,57!sj%O1O2S5!$,l&58!s<&!ya$!$,l&59!s<'S5!$,l-5!$,l%5!$,l1!u39>Q!t}7f0O2S5;!tg-;!tg/<!tg'<!tg/=!tg'=!tg,>!tg/!$]8$Q5>!tg1!$L:%MQ2SfXfWQ2GfVQ19fRO!$+|'3S5?fUfTfSf>f=fE!$wb&Q2T!x>$2T!$,j$!$nV+?!sc+!$nV+?f>f0Q!$n>2>!xU-!$Sp+@O!$Sp&[fZQ2GfYQ!#=f%!#<]&fXfWfV!vt,!us$fAO1f9O2S5@!uc$S5AQ2a!w5,A!#>m,!sM$B!wC'g01M\S5C!$Ax%g01O5S5DQ1!$]g,A!yR%!sc%4g01OTS5E!$BR'O3O!$6j,!s<'f9!w}%Q2jQ3v!s4$2S5FO2Q5@O2S5G!w\&G!yE;2jf0!t{%H!x:+!uG+@Q!u9$!sv%HO2S5I!sv&I!sv00!$Qh'3z!vI&@O1f8O2S5!$]O$!$:`'Q!s7%3Q2X!s1&2O2Q5A!$;+-!si&BO1f:O!%-@$Q13f^f]Q2Gf\Q!#b~$Q!#ad%3S5Kf[fZfY!$8e&!u:0D!w[&XO1f<O2S5!$\C+!wV%XO1Q!wQ2D!wQ%!sY%4Q!wL%X!wL8!s<$f<!wL,!#6i$!s=,2S5M!s@%!t~%!tS%NO2S5O!y\&PQ5O!wf7!u@2CQ!u2$!su$!sg%Q!sg&RQ5Q!},3!$9N&!tH&CO1f;!vk&S5SQ2S!vn$!vY'fDfCfKO9S5T!}3,D!}3%C!w'%Ug01Pkf_f^Q2Gf]Q!#dE%!%&c$O3S5Vf\!|^%af!%1f$7fYO1f=O2S5WO2S5X!wV%!s3%Y!wK0Y!wK5E!wK%!si%!wK'Y!wK8!s<$f=!wK3!s=,2S5Z!v#&E!ta'[Q16g01RD!uI$!u4'fE!tp$fLO:S5\O<Q13!sF0!wX,5XQ5ZO2S5]Q5[O2S5^!|O25Y!sG&_!sG&!$[C$O8f0i2V2RRpB212Vi2W3EQ!#@^$W!{N'!{9+5PQ5RO8S5aeQ5aei2X1e!|z$X!#]p$<Q5SO1Q5TQ!wg$Sg!t|15]Q!tM$g01UF!sA2X!tp%Q5\O:O:!u_45^Q5`O8f!#M|$V!tn;OQ5QO8S5beQ5bei2Y1n!tn$Y!$Gh$Z1rn10212E12Z01!#O1$X1112Y!sx$E!s+$Z!#7K%f0O6!s7$D!t=,XfWQ!#8o&!#;,:!z+%!#>4$2S5cO2S5d!yw0R!yw+55!yb&R!yb'S5e!#;S,e!sl%!#;S$f!#;S&f!s<&2S5gO2S5h!#;V&h!s?,i!#;V-i!#6$%i!#=?F=Q!u&%jQ!t+%!%-i&5k!t+,!%-h-5!%-h%5!%-h1O8S5meQ5me!vXF!v@+!#>X$!v@$5O2S5n!v+-n!v+/o!v+'o!te,pO2S5!%,]&5q!s?,!%,\-5!%,\%5r!v+D5jQ!sz%s!sz's!sz,t!sz/t!sz&t!uz3e!$Kz3!#D>%!#UT$[2ES!yu$[!zg$Gf0O1!zb20!zb7i2\4Hlen!s4$\i2]3!s3']!$}b%7O1O1g01Vb!s4&!#TN<!#S;1~!$1b,d!#gG6h!#TH%u!#SZ&u!sj=^!sj1!#T%:o!$G}f!#P34!#cYO!#PJ@}!$a211!t6E!#U59!%LzCz!#fr1!$,ie24Q1zO!$,i:!u5:;!#d$C@!u@E=Q!%K}+!#S?\!#S#05!$=%&3f1!$bJ$Q1?Q3}!#RI%2!#R}%!#}a$!#S?%GO2Q4PQ1=!s+$>f5Q1NO!#RHZ!#R0+:O!$=;&NO!$=;+!s4&7!s,%!sL$f3f>fFfDfIO9!ua$:i2^!$b`%!ux%^!s+$@O2O6i2_2P!#;3$_i2`2A!s2%`Q!%1n$f7O6Q!%4p$f8O6Q!%2;$!#:O+Q!%:E$!s7-!%CQ$!#:q2i2a3s2'!s3$ai2b3s1!s3%bQ13fIfHQ2GfG!#C9%Q!%Hr$!#oN$3fFfEfDQ2I!sA$2IfBO1O8ei2c3Ebl!sk$c!s+$Qi2d3Es!%P0$di2e3PL1!s3$ei2f3I!tM&fi2g3I!tM&gi2h2R!s2%hQ2FQ2JQ2Kg01X2S5vf<f9f0O3Q5vf;f8!#Ma+<O!#Ma$>!$'H%!%O[+0121!$'Z$;O1g01YT!%LK6O6O3O4O4i2i3P3!$S@$ii2j3PL!wF%j!s+$Oi2k3B!u;&ki2l2PZ!t1$!#x5$P!s+$!#fR$Ni2m2I!tO%mi2n2I!%RP$ni2o1R!s1$oi2p2s!sI%pi2q2s!sI%qi2r2pm!s2$ri2s2m!%Hv$si2t3bnd!s3$ti2u1B!s1$ui2v1!$ag$vi2w1W!s1$wo").
Qed.

Lemma INV_putShortMSB s b : INV s -> INV (putShortMSB s b).
Proof. intros I. unfold putShortMSB. apply INV_put_byte, INV_put_byte, I. Qed.
Lemma putShortMSB_pending s b : ds_pending (putShortMSB s b) = ds_pending s + 2.
Proof. unfold putShortMSB. rewrite !put_byte_pending. lia. Qed.
