(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateTaintTally.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintBits.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_DeflateTaintTally () := KReplay.lz_vm "##:eI99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00K!sD+4Init5Logic3and01I!sA72eq00C!s@19Datatypes3fstI!sC;4bool00C!ugf5Trees=tr_tally_distC!vgs@set_dyn_dtree_fc!t0}l!t0{<set_sym_nex!v@u?set_pending_buf!t/gA!t/&TaintTally5td_pbC56Stdlib6ZArith6BinInt1Z3add!uPt;ds!vU+K!|O?2!sD=8positive03!v7}!yJi!t&:d!~G=snd!wX=eqb!wXt:!wX&en!x\h6ZIface3arr!#4?gZProg3blk!#5U;6option00!#8@s5cstrm!#7r92eq01K!#9[~te01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition tl_pb (s : deflate_state) (c : Z) : arr :=
  arr_set (arr_set (arr_set (ds_pending_buf s) (ds_lit_bufsize s + ds_sym_next s) (wrap8 0))
                   (ds_lit_bufsize s + (ds_sym_next s + 1)) (wrap8 0))
          (ds_lit_bufsize s + (ds_sym_next s + 1 + 1)) (wrap8 (wrap8 c)).
Definition tl_fc (s : deflate_state) (c : Z) : arr :=
  arr_set (ds_dyn_ltree_fc s) (wrap8 c) (wrap16 (arr_get (ds_dyn_ltree_fc s) (wrap8 c) + 1)).

Lemma tr_tally_lit_shape s c :
  fst (tr_tally_lit s c) = set_dyn_ltree_fc (set_sym_next (set_pending_buf s (tl_pb s c)) (ds_sym_next s + 1 + 1 + 1)) (tl_fc s c)
  /\ snd (tr_tally_lit s c) = Z.eqb (ds_sym_next s + 1 + 1 + 1) (ds_sym_end s).
Proof. split; destruct s; reflexivity. Qed.
Lemma tl_pb_len s c : arr_len (tl_pb s c) = arr_len (ds_pending_buf s).
Proof. unfold tl_pb. rewrite !arr_len_set. reflexivity. Qed.
Lemma tl_fc_len s c : arr_len (tl_fc s c) = arr_len (ds_dyn_ltree_fc s).
Proof. unfold tl_fc. rewrite !arr_len_set. reflexivity. Qed.

Definition td_pb (s : deflate_state) (d l : Z) : arr :=
  arr_set (arr_set (arr_set (ds_pending_buf s) (ds_lit_bufsize s + ds_sym_next s) (wrap8 (wrap16 d)))
                   (ds_lit_bufsize s + (ds_sym_next s + 1)) (wrap8 (Z.shiftr (wrap16 d) 8)))
          (ds_lit_bufsize s + (ds_sym_next s + 1 + 1)) (wrap8 (wrap8 l)).
Definition td_lcode (l : Z) : Z := arr_get length_code_a (wrap8 l) + LITERALS + 1.
Definition td_dcode (d : Z) : Z := d_code (wrap16 (wrap16 d - 1)).
Definition td_fc (s : deflate_state) (l : Z) : arr :=
  arr_set (ds_dyn_ltree_fc s) (td_lcode l) (wrap16 (arr_get (ds_dyn_ltree_fc s) (td_lcode l) + 1)).
Definition td_fd (s : deflate_state) (d : Z) : arr :=
  arr_set (ds_dyn_dtree_fc s) (td_dcode d) (wrap16 (arr_get (ds_dyn_dtree_fc s) (td_dcode d) + 1)).

Lemma tr_tally_dist_shape s d l :
  fst (tr_tally_dist s d l) = set_dyn_dtree_fc (set_dyn_ltree_fc (set_sym_next (set_pending_buf s (td_pb s d l)) (ds_sym_next s + 1 + 1 + 1)) (td_fc s l)) (td_fd s d)
  /\ snd (tr_tally_dist s d l) = Z.eqb (ds_sym_next s + 1 + 1 + 1) (ds_sym_end s).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateTaintTally ()) [] "##Q|p%1p'2g0000S10g001QS11Q11g001og002JS12Q!sA$2dS13!s1%3AS14g003aS15f2f1f0O3S16O3g0059S17g006[S18g008=S19g009[S1:f2g00;<S1;!s]'O2g00<XS1<Q!s%$g00=5S1=f2O1g00>RS1>g00?0S1?O1O2Q1>Q!s03S1@!sm$?US1Af2f0O2!s6$A1S1Bf2f1O2O2O3Q12Q!u-$BMS1CQ10Q14Q!u+&BjS1DQ1@g00CGS1Ef2O1!sZ%0!s]$0Q!us$!sX$5f0!s{$3S1FO3Q17Q18Q19Q1:f0Q1;!sD'O2Q!uK'Q1=f0O1!u27!u</GO2Q1Af0!u#%Q1Bf0f2!u2%f2!w\%DcS1HQ!wj$!s%@H!s+'!sSG!s%;H!s%4!sA2!s2+!sn?g00F2S1Ig00G@S1JQ1IO1Q!s-:g00GbS1Kg00I;S1L!w:$!w#,g00IUfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3!zw&rS1MQ1;Q1Mp+026p+025!xb3Q1M!xcEN!xc$!sn&5!xg&!s}'!xk$2i207ds_strmpB0120i21Bds_pending_buf_blk!sB$1i22;ds_head!s;+2i23;ds_prev!s;+3i24=ds_window!s=+4i25;ds_sel!s|,5i26=ds_high_water!s=$6i27;ds_bi_valid!s;$7i289!s;%buf!s9$8i299ds_insert!s9$9i2::ds_matches!s:$:i2;=!u_$atic_len!s=$;i2<:ds_opt!s:+<i2=:ds_sym_en!tG%=i2>;!s:&nex!t6%>i2?>ds_lit_bufsize!s>$?i2@8ds_depth!s8$@i2A!vX&p_max!s;$Ai2B!s;+!tK'Bi2C7!s;&!s7$Ci2D!u~$l_coun!tH%Di2E>!s;%max_cod!tH%Ei2F=ds_d!s=1Fi2G=ds_!sT2Gi2H=!sl%tree_dl!s=$Hi2I!s=/fc!s=$Ii2J?ds_dyn_d!sV/Ji2K!s?1!sX&Ki2L!s?'l!sX/Li2M!s?1!sX&Mi2N=ds_nice!x,%!s=$Ni2O=ds_good!s=-Oi2P!w[$trategy!s;$Pi2Q8ds_leve!t<%Qi2RA!x}$x_lazy!sh-Ri2SC!sA&chain_leng!w{&Si2T>!{@'!s>-Ti2U<ds_lookahea!y8%Ui2V>!z3'_sta!zK&Vi2W!ts&!s;,Wi2XB!sS+availabl!w\%Xi2Y=!tE'!ty,Yi2Z?!sY+!t]-Zi2[!xz%ock!tG-[i2\!|f$ash_shif!s=%\i2]<!s='mas!};%]i2^!s<+bit!|C%^i2_!s<+!{E+_i2`8!}$%_!tQ%`i2a!zs&!v'%ai2b7!u:&!s7$bi2c>!~o,!sr+ci2d9!s>+!s9$di2e!s9$!tl,ei2f!s9%!ti+fi2g!s9%!sr+gi2h!{L$ast_flus!tk%hi2i9ds_metho!tm%ii2j:ds_gzinde!}D%ji2k9!s:$!u<+ki2l7ds_wr!}B&li2m:!#5s+!s:$mi2n>!#6/,ou!w-%ni2oC!#6G1!ty+oi2p>!sC1!s>$pi2q9!#4T%u!u_%q!#:1~!#:1Li2r1dn0112r0001r112q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123122121120!#Bb&4Q!#C<+FO3Q1DQ1GQ1Ef0!#C2$f2!#?uF!sJ-!#AU~!#AUKQ1IQ!#AKAQ1KQ1L!un$DQ1NQ1EQ1M!uj$2!z=$0!s+$1!s+$!s8%3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!#:h$!#3H$!~L%!~:%!#35$!#4B$i!s+$j!s+$!#59$!#:I$!#Bb$!#>H$o!s+$!#4#$!~c~!~cO!~^~!~^~!~^?O4i2s1!wC%!#6n$ri2t1!s1%to").
Qed.
Lemma td_pb_len s d l : arr_len (td_pb s d l) = arr_len (ds_pending_buf s).
Proof. unfold td_pb. rewrite !arr_len_set. reflexivity. Qed.
Lemma td_fc_len s l : arr_len (td_fc s l) = arr_len (ds_dyn_ltree_fc s).
Proof. unfold td_fc. rewrite !arr_len_set. reflexivity. Qed.
Lemma td_fd_len s d : arr_len (td_fd s d) = arr_len (ds_dyn_dtree_fc s).
Proof. unfold td_fd. rewrite !arr_len_set. reflexivity. Qed.

Lemma INV_tr_tally_lit s c : INV s -> INV (fst (tr_tally_lit s c)).
Proof.
  intros I. rewrite (proj1 (tr_tally_lit_shape s c)). pose proof (tl_pb_len s c) as L1. pose proof (tl_fc_len s c) as L2.
  pose proof (iv_tl s I) as TL. destruct I; constructor; dsr; rewrite ?L1, ?L2; try assumption; try lia.
Qed.
Lemma INV_tr_tally_dist s d l : INV s -> INV (fst (tr_tally_dist s d l)).
Proof.
  intros I. rewrite (proj1 (tr_tally_dist_shape s d l)). pose proof (td_pb_len s d l) as L1. pose proof (td_fc_len s l) as L2. pose proof (td_fd_len s d) as L3.
  pose proof (iv_tl s I) as TL. destruct I; constructor; dsr; rewrite ?L1, ?L2, ?L3; try assumption; try lia.
Qed.

Lemma wrap8_byte z : 0 <= wrap8 z < 256.
Proof. pose proof (wrap8_range z). change (2 ^ 8) with 256 in H. exact H. Qed.

Lemma tl_pb_aeq B s1 s2 c : ds_lit_bufsize s2 = ds_lit_bufsize s1 -> ds_sym_next s2 = ds_sym_next s1 ->
  aeq B (ds_pending_buf s1) (ds_pending_buf s2) ->
  aeq (Bx B (ds_lit_bufsize s1 + ds_sym_next s1) (ds_lit_bufsize s1 + ds_sym_next s1 + 3)) (tl_pb s1 c) (tl_pb s2 c).
Proof.
  intros E1 E2 A. unfold tl_pb. rewrite E1, E2.
  eapply aeq_mono; [apply aeq_set, aeq_set, aeq_set; exact A|].
  unfold Bx. intros i [X|X]; [left; left; left; exact X|].
  destruct (Z.eq_dec i (ds_lit_bufsize s1 + ds_sym_next s1)); [left; left; right; lia|].
  destruct (Z.eq_dec i (ds_lit_bufsize s1 + (ds_sym_next s1 + 1))); [left; right; lia|right; lia].
Qed.
Lemma td_pb_aeq B s1 s2 d l : ds_lit_bufsize s2 = ds_lit_bufsize s1 -> ds_sym_next s2 = ds_sym_next s1 ->
  aeq B (ds_pending_buf s1) (ds_pending_buf s2) ->
  aeq (Bx B (ds_lit_bufsize s1 + ds_sym_next s1) (ds_lit_bufsize s1 + ds_sym_next s1 + 3)) (td_pb s1 d l) (td_pb s2 d l).
Proof.
  intros E1 E2 A. unfold td_pb. rewrite E1, E2.
  eapply aeq_mono; [apply aeq_set, aeq_set, aeq_set; exact A|].
  unfold Bx. intros i [X|X]; [left; left; left; exact X|].
  destruct (Z.eq_dec i (ds_lit_bufsize s1 + ds_sym_next s1)); [left; left; right; lia|].
  destruct (Z.eq_dec i (ds_lit_bufsize s1 + (ds_sym_next s1 + 1))); [left; right; lia|right; lia].
Qed.

Lemma fc_aeq_bump (P : Z -> Prop) a b n len : aeq P a b -> arr_len a = len -> 0 <= n < len -> P n ->
  aeq P (arr_set a n (wrap16 (arr_get a n + 1))) (arr_set b n (wrap16 (arr_get b n + 1))).
Proof.
  intros A L Hn Pn. rewrite <- (aeq_get _ _ _ n A ltac:(rewrite L; exact Hn) Pn). apply aeq_set_keep. exact A.
Qed.

Lemma tr_tally_lit_rel W C B bnd ms pm s1 s2 c :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
  snd (tr_tally_lit s1 c) = snd (tr_tally_lit s2 c)
  /\ REL W C (Bx B (ds_lit_bufsize s1 + ds_sym_next s1) (ds_lit_bufsize s1 + ds_sym_next s1 + 3)) bnd ms pm
         (fst (tr_tally_lit s1 c)) (fst (tr_tally_lit s2 c)).
Proof.
  intros R I1 I2. rewrite (proj1 (tr_tally_lit_shape s1 c)), (proj1 (tr_tally_lit_shape s2 c)), (proj2 (tr_tally_lit_shape s1 c)), (proj2 (tr_tally_lit_shape s2 c)).
  rewrite (rel_sym_next _ _ _ _ _ _ _ _ R). split; [rel_fields R; reflexivity|].
  eapply rel_set_dyn_ltree_fc.
  - apply rel_set_sym_next. eapply rel_set_pending_buf; [exact R|]. apply tl_pb_aeq; [apply (rel_lbs _ _ _ _ _ _ _ _ R)|apply (rel_sym_next _ _ _ _ _ _ _ _ R)|exact (r_pb _ _ _ _ _ _ _ _ R)].
  - unfold tl_fc. pose proof (wrap8_byte c). eapply fc_aeq_bump; [exact (r_lfc _ _ _ _ _ _ _ _ R)|exact (proj1 (iv_tl s1 I1))|lia|unfold L_CODES; lia].
Qed.

Lemma tr_tally_dist_rel W C B bnd ms pm s1 s2 d l :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
  snd (tr_tally_dist s1 d l) = snd (tr_tally_dist s2 d l)
  /\ REL W C (Bx B (ds_lit_bufsize s1 + ds_sym_next s1) (ds_lit_bufsize s1 + ds_sym_next s1 + 3)) bnd ms pm
         (fst (tr_tally_dist s1 d l)) (fst (tr_tally_dist s2 d l)).
Proof.
  intros R I1 I2. rewrite (proj1 (tr_tally_dist_shape s1 d l)), (proj1 (tr_tally_dist_shape s2 d l)), (proj2 (tr_tally_dist_shape s1 d l)), (proj2 (tr_tally_dist_shape s2 d l)).
  rewrite (rel_sym_next _ _ _ _ _ _ _ _ R). split; [rel_fields R; reflexivity|].
  pose proof (length_code_bound (wrap8 l)) as HL.
  assert (HD : 0 <= d_code (wrap16 (wrap16 d - 1)) < 30) by (unfold d_code; destruct (Z.ltb _ 256); apply dist_code_bound).
  eapply rel_set_dyn_dtree_fc; [eapply rel_set_dyn_ltree_fc|].
  - apply rel_set_sym_next. eapply rel_set_pending_buf; [exact R|]. apply td_pb_aeq; [apply (rel_lbs _ _ _ _ _ _ _ _ R)|apply (rel_sym_next _ _ _ _ _ _ _ _ R)|exact (r_pb _ _ _ _ _ _ _ _ R)].
  - unfold td_fc, td_lcode in *. eapply fc_aeq_bump; [exact (r_lfc _ _ _ _ _ _ _ _ R)|exact (proj1 (iv_tl s1 I1))|unfold LITERALS, L_CODES in *; lia|unfold LITERALS, L_CODES in *; lia].
  - unfold td_fd, td_dcode in *. dsr. eapply fc_aeq_bump; [exact (r_dfc _ _ _ _ _ _ _ _ R)|exact (proj1 (proj2 (proj2 (iv_tl s1 I1))))|unfold D_CODES in *; lia|unfold D_CODES in *; lia].
Qed.
