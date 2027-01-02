(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/BitsModel2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_BitsModel2 () := KReplay.lz_vm "##?6I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2lt!sB<3subC!u3x8Buf_size!t,y;ds_bi_validC!v6+4Init5Logic8eq_ind_rI!sD19Datatypes4bool00K!sFA1I!t+72eq00!uPy<set!uQ,!t1x:!t1&buf!wdzset_pending!t0y?!t0-!u>p6ZIface6wrap16!|G=lor!uPy9!{@%buf!tK<6shiftl!ujs7arr_set!uNy>ds!wwx!{@1!t3,!v<s5wrap8!wZ<4landK!#7H>2!sD=8positive01!sKG3!zU=add!yMBr!t0G2K!#5L:1!{y>tb!#7175proj2!te=ltb_l!z4m5Trees9send_bits!t#l9SendModel4upd4!s~l:Bits!s~$25sb_nb".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition sb_nb (s : deflate_state) (v : Z) : Z :=
  wrap16 (Z.lor (ds_bi_buf s) (Z.shiftl (wrap16 v) (ds_bi_valid s))).

Lemma send_bits_flush_eq : forall s v l, Buf_size - l < ds_bi_valid s ->
  send_bits s v l =
    upd4 s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s v) 255)))
                    (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s v)) 8)))
         (ds_pending s + 1 + 1)
         (Z.shiftr (wrap16 v) (Buf_size - ds_bi_valid s))
         (ds_bi_valid s + l - Buf_size).
Proof.
  ltac2:(KReplay.run1z (kr_t_BitsModel2 ()) [] "##9Yp%1p'2g0000S10g001VS11Q11g0024S12g002PS13g002mS14f0O2g004LS15f2O1!s4$5ng006LS16g006lS17Q!s1$7LS18Q10Q16Q10f0g007fS19g009IS1:g00:jS1;g00<LS1<Q1;Q1<Q1:f4g00>2S1=g00?IS1>g00?fS1?f4O1g00AFS1@Q1=f3O1Q15f4O1O2O2O1S1AO2S1Bg00AfS1C!uA%C>S1DQ1B!sb$DcS1E!s3'FDS1Fg00GZS1GQ1?!s>$S1Hg00H8S1Ig00HVS1JQ!s%4g00I;S1KO1!s$1S1LO2O1O4O2S1Mg00I`S1NQ1EQ1MO1Q1IQ!sZ$2O2S1OQ!tp$Q1DQ1OO1!sK$!s-$Fg00J=S1PQ1=Q1H!s^$g00J]S1QQ!s%&!tH+S1R!t@,SQ!t;&S!t;3TQ!su$!vQ%3Q14Q15Q1T!vX&2S1U!s=$N!s=$UO1f2O2Q14O!s,$9Q1B!sB'B!sB%O2n010!s#$20100!sK$:!x2%f4!uP'!uV&f4!uU$!s,%FQ1GQ1AQ!vH'!u%%!sB%!u$'S1V!sO$!ux%AO1Q!u\,!sV$V!uT/!uQ6!y&+2!uM+f4!uL0O3i201bpB0120g00KB!zj$!u<-3!u<3!t/$E!s,%!u<%=Q1>Q1?!s9%!zQ$2!zQ%3!zQ,W!u`33!u`1X!u`-W!u`5X!sR/Y!uc+2!uc/!t<&S1Z!uf/3O1f1!uf&S1[O2S1\!}h$K\S1]!sd%f!s}$^!sk+S1_g00L9Q18!}n$_Q17O3Q1!s}%4f!t4$`!w#+pB1000!sE$!sj,!sb']Q!sP-!sn$!sU%g00LT!sW/f0O4O6Q!#34,!tG$!wQ,!~y,3Q1WO2S1a!|J-a!w]$!s-&!w^%?!s4$S1bQ!}F/c!|+'c!|+3d!su-d!su&d!su&!w`%b!w`0S1e!sr'e!sr3f!wh6Q1f!|x,g!|x-g!wj-!|x&a!sB'a!sB%!|x5\O3e!vL%g00M4f3f2f1O3g00NM!ztEg00Oef3!x9%h!z[-!zG/h!ue-Q1YQ1ZQ1[O5O3ei211H!|D$1i221l!s1$2i231v!s1$3i241s!s1$4o").
Qed.

Lemma send_bits_keep_eq : forall s v l, ~ (Buf_size - l < ds_bi_valid s) ->
  send_bits s v l = upd4 s (ds_pending_buf s) (ds_pending s) (sb_nb s v) (ds_bi_valid s + l).
Proof.
  intros s v l H. unfold send_bits, upd4, sb_nb. cbv zeta.
  rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity.
Qed.

Lemma bi_windup_eq2 : forall s, 8 < ds_bi_valid s ->
  bi_windup s =
    upd4 s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (ds_bi_buf s) 255)))
                    (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (ds_bi_buf s)) 8)))
         (ds_pending s + 1 + 1) 0 0.
Proof.
  intros s H. unfold bi_windup, put_short, put_byte, upd4. cbv zeta.
  rewrite (proj2 (Z.ltb_lt _ _) H). reflexivity.
Qed.

Lemma bi_windup_eq1 : forall s, 0 < ds_bi_valid s <= 8 ->
  bi_windup s =
    upd4 s (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (ds_bi_buf s))) (ds_pending s + 1) 0 0.
Proof.
  intros s H. unfold bi_windup, put_byte, upd4. cbv zeta.
  rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
Qed.

Lemma bi_windup_eq0 : forall s, ds_bi_valid s <= 0 ->
  bi_windup s = upd4 s (ds_pending_buf s) (ds_pending s) 0 0.
Proof.
  intros s H. unfold bi_windup, upd4. cbv zeta.
  rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity.
Qed.

Lemma bi_flush_eq16 : forall s, ds_bi_valid s = 16 ->
  bi_flush s =
    upd4 s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (ds_bi_buf s) 255)))
                    (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (ds_bi_buf s)) 8)))
         (ds_pending s + 1 + 1) 0 0.
Proof.
  intros s H. unfold bi_flush, put_short, put_byte, upd4. rewrite H. reflexivity.
Qed.

Lemma bi_flush_eq8 : forall s, 8 <= ds_bi_valid s -> ds_bi_valid s <> 16 ->
  bi_flush s =
    upd4 s (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (ds_bi_buf s))) (ds_pending s + 1)
         (Z.shiftr (ds_bi_buf s) 8) (ds_bi_valid s - 8).
Proof.
  intros s H1 H2. unfold bi_flush, put_byte, upd4. cbv zeta.
  rewrite (proj2 (Z.eqb_neq _ _) H2). rewrite (proj2 (Z.leb_le _ _) H1). reflexivity.
Qed.

Lemma bi_flush_eq0 : forall s, ds_bi_valid s < 8 ->
  bi_flush s = upd4 s (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s).
Proof.
  intros s H. unfold bi_flush, upd4. cbv zeta.
  replace (ds_bi_valid s =? 16) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite (proj2 (Z.leb_gt _ _)) by lia. destruct s; reflexivity.
Qed.

Lemma upd4_self : forall s, upd4 s (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) = s.
Proof. intros s. destruct s; reflexivity. Qed.

Lemma sb_nb_range : forall s v, 0 <= sb_nb s v < 2 ^ 16.
Proof. intros. unfold sb_nb. apply wrap16_range'. Qed.

Lemma shiftr_wrap16_range : forall v k, 0 <= k -> 0 <= Z.shiftr (wrap16 v) k < 2 ^ 16.
Proof.
  intros v k Hk. pose proof (wrap16_range' v). rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk).
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. nia.
Qed.

Lemma szwrap32_mod16 : forall x, (szwrap 32 x) mod 2 ^ 16 = x mod 2 ^ 16.
Proof.
  intros x. rewrite <- (mod_pow2_mod_pow2 (szwrap 32 x) 32 16) by lia.
  rewrite szwrap_eqm by lia. apply mod_pow2_mod_pow2. lia.
Qed.
