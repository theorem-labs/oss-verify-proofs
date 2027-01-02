(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/TrSmallModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_TrSmallModel () := KReplay.lz_vm "##j0I99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00C!t3j6ZIface3arrI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic2eq!tYm9SendModel4upd4!s}k5ZProg3blk!u929Datatypes6option00!x%x5cstrm00K!v`;1K!yH~!yH'1!x/83and00C56Stdlib6ZArith6BinInt1Z2leK!y+?1C!u0w;ds_bi_valid!tM@2!sD=8positive!sKI3!u?x9!u?%buf!w$>t!sB<3powC!w|78eq_ind_r!wEyset_pending!|A<4bool00C!sF<negb!uP=eqb!u2x?!u2-!w>$!#3KjTrees9put_short!s~rbi_windup!s~rsend_bits!{jG1!#9Jq6wrap16!xs<4lnot!tBr8arr_blit!ytx>ds!ysw!t20:!t2,!#4B{window!}T=add!tJlTrSmallModel8tsb_tail!t+x6tsb_hA!t&~P!wXx<set!#;6'!yjy!t0&!zrn!|~&7arr_se!}}s5wrap8!#3@=and!sD<6shiftr!tar4parr!yrx;!yr$ead_eq!uK<7add_0_l!#8op?tr_stored_block!vr=modulo!#39<div!#@976!#@9$!x9=ones!sD<9bits_inj'!#?O<and!#?O<7testbi!#BB=lt!sd=8ltb_spec!#A=;8BoolSpec!#IU3!#Aa21!t4<>pow_pos_nonneg!#Hv74True!#Hw=:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!sW'!v[<div_mod!xG83no!vt>mul!sC<=mod!uf$bou!y0>!sM$neg!sM25!uH$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!wp=list01I!v`5:ZM!s1';!tv%!}2$!#Ru3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!sIF2K!v=A1!sF<!#V[&2!t}I5!vfF3!x9<8B!sJ&C!{&@CZ!sT$Checker_s!|p$!sX@=!sX0C!zv<4find!#5aA2!{{@!y_G:!sJF5!zoB2!sjF2!u_+4Bool!s'$;andb_true_r!sE6<!sE$false_r!#53;C!#:6%_ones!#7-B9land_spec!sI<;!#A&$!sKA!sn%!#<_??!sn&div_pow2!#A#w<lnot_mod_mo!#8N<7!sG&!wmF7!}vE7!#\7=N!}RK!#_&85Fals!#eim9Bits!#DH$!#SH$_mod'!t+u:wrap8!t'%!wK;4lxo!{+=3opp!z+>xor_m1_r".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma upd4_pending_buf : forall s A P B V, ds_pending_buf (upd4 s A P B V) = A.
Proof. intros. reflexivity. Qed.
Lemma upd4_pending : forall s A P B V, ds_pending (upd4 s A P B V) = P.
Proof. intros. reflexivity. Qed.
Lemma upd4_bi_buf : forall s A P B V, ds_bi_buf (upd4 s A P B V) = B.
Proof. intros. reflexivity. Qed.
Lemma upd4_bi_valid : forall s A P B V, ds_bi_valid (upd4 s A P B V) = V.
Proof. intros. reflexivity. Qed.
Lemma upd4_upd4 : forall s A P B V A' P' B' V',
  upd4 (upd4 s A P B V) A' P' B' V' = upd4 s A' P' B' V'.
Proof. ltac2:(KReplay.run1z (kr_t_TrSmallModel ()) [] "##BIp%1p'2g0000S10g001US11g002hS12Q!s%&1Q!s2,0g003F!s-&`S13Q13f0f8f7f6f5O5f4f3f2f1O5!s?%!s5+O3f8!st4!s%;1!s+'!sSG!s%;1!s%4!sA2!s2+!sn?g0057S14g006IS15Q14O1Q!s-:g006kg008HQ10Q13g008bfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9!wU'!wD'f0Orp+028p+027p+026p+025O5O2i207ds_strmpB0120i21Bds_pending_buf_blk!sB$1i22;ds_head!s;+2i23;ds_prev!s;+3i24=ds_window!s=+4i25;ds_sel!s|,5i26=ds_high_water!s=$6i27;ds_bi_valid!s;$7i289!s;%buf!s9$8i299ds_insert!s9$9i2::ds_matches!s:$:i2;=!u_$atic_len!s=$;i2<:ds_opt!s:+<i2=:ds_sym_en!tG%=i2>;!s:&nex!t6%>i2?>ds_lit_bufsize!s>$?i2@8ds_depth!s8$@i2A!vX&p_max!s;$Ai2B!s;+!tK'Bi2C7!s;&!s7$Ci2D!u~$l_coun!tH%Di2E>!s;%max_cod!tH%Ei2F=ds_d!s=1Fi2G=ds_!sT2Gi2H=!sl%tree_dl!s=$Hi2I!s=/fc!s=$Ii2J?ds_dyn_d!sV/Ji2K!s?1!sX&Ki2L!s?'l!sX/Li2M!s?1!sX&Mi2N=ds_nice!x,%!s=$Ni2O=ds_good!s=-Oi2P!w[$trategy!s;$Pi2Q8ds_leve!t<%Qi2RA!x}$x_lazy!sh-Ri2SC!sA&chain_leng!w{&Si2T>!{@'!s>-Ti2U<ds_lookahea!y8%Ui2V>!z3'_sta!zK&Vi2W!ts&!s;,Wi2XB!sS+availabl!w\%Xi2Y=!tE'!ty,Yi2Z?!sY+!t]-Zi2[!xz%ock!tG-[i2\!|f$ash_shif!s=%\i2]<!s='mas!};%]i2^!s<+bit!|C%^i2_!s<+!{E+_i2`8!}$%_!tQ%`i2a!zs&!v'%ai2b7!u:&!s7$bi2c>!~o,!sr+ci2d9!s>+!s9$di2e!s9$!tl,ei2f!s9%!ti+fi2g!s9%!sr+gi2h!{L$ast_flus!tk%hi2i9ds_metho!tm%ii2j:ds_gzinde!}D%ji2k9!s:$!u<+ki2l7ds_wr!}B&li2m:!#5s+!s:$mi2n>!#6/,ou!w-%ni2oC!#6G1!ty+oi2p>!sC1!s>$pi2q9!#4T%u!u_%q!#96~!#96Li2r1dn0112r0001r112q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123122121120i2s2V'!w/$si2t2B!s2%ti2u2P!s2%ui2v2A!s2%vi2w1V!s1$wi2x1B!s1$xi2y1P!s1$yi2z1A!s1$zi2{1!x2%{o").
Qed.

Lemma sb_nb_0 : forall s, 0 <= ds_bi_buf s < 2 ^ 16 -> sb_nb s 0 = ds_bi_buf s.
Proof.
  intros s H. unfold sb_nb. change (wrap16 0) with 0. rewrite Z.shiftl_0_l, Z.lor_0_r.
  rewrite wrap16_mod'. apply Z.mod_small. exact H.
Qed.

Lemma shiftr_wrap16_0 : forall k, Z.shiftr (wrap16 0) k = 0.
Proof. intros k. change (wrap16 0) with 0. apply Z.shiftr_0_l. Qed.

Lemma static_ltree_fc_256 : arr_get static_ltree_fc END_BLOCK = 0.
Proof. vm_compute. reflexivity. Qed.
Lemma static_ltree_dl_256 : arr_get static_ltree_dl END_BLOCK = 7.
Proof. vm_compute. reflexivity. Qed.

Lemma tr_align_unfold : forall s, tr_align s = bi_flush (send_bits (send_bits s 2 3) 0 7).
Proof.
  intros s. unfold tr_align, send_code. rewrite static_ltree_fc_256, static_ltree_dl_256. reflexivity.
Qed.

Section Align.
Variable s : deflate_state.
Local Notation A := (ds_pending_buf s).
Local Notation pend := (ds_pending s).
Local Notation bb := (ds_bi_buf s).
Local Notation bv := (ds_bi_valid s).
Local Notation nb := (sb_nb s 2).
Hypothesis Hbb : 0 <= bb < 2 ^ 16.

Let Hnb : 0 <= nb < 2 ^ 16 := sb_nb_range s 2.

Lemma tr_align_eq1 : 0 <= bv < 6 ->
  tr_align s = upd4 s (arr_set A pend (wrap8 nb)) (pend + 1) (Z.shiftr nb 8) (bv + 2).
Proof.
  intros H. rewrite tr_align_unfold.
  rewrite (send_bits_keep_eq s 2 3) by (unfold Buf_size; lia).
  rewrite send_bits_keep_eq by (rewrite upd4_bi_valid; unfold Buf_size; lia).
  rewrite sb_nb_0 by (rewrite upd4_bi_buf; exact Hnb).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  rewrite bi_flush_eq8 by (rewrite upd4_bi_valid; lia).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  f_equal. lia.
Qed.

Lemma tr_align_eq2 : bv = 6 ->
  tr_align s = upd4 s (arr_set (arr_set A pend (wrap8 (Z.land nb 255))) (pend + 1) (wrap8 (Z.shiftr (wrap16 nb) 8)))
                      (pend + 1 + 1) 0 0.
Proof.
  intros H. rewrite tr_align_unfold.
  rewrite (send_bits_keep_eq s 2 3) by (unfold Buf_size; lia).
  rewrite send_bits_keep_eq by (rewrite upd4_bi_valid; unfold Buf_size; lia).
  rewrite sb_nb_0 by (rewrite upd4_bi_buf; exact Hnb).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  rewrite bi_flush_eq16 by (rewrite upd4_bi_valid; lia).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_upd4.
  reflexivity.
Qed.

Lemma tr_align_eq3 : 7 <= bv <= 13 ->
  tr_align s = upd4 s (arr_set (arr_set A pend (wrap8 (Z.land nb 255))) (pend + 1) (wrap8 (Z.shiftr (wrap16 nb) 8)))
                      (pend + 1 + 1) 0 (bv - 6).
Proof.
  intros H. rewrite tr_align_unfold.
  rewrite (send_bits_keep_eq s 2 3) by (unfold Buf_size; lia).
  rewrite send_bits_flush_eq by (rewrite upd4_bi_valid; unfold Buf_size; lia).
  rewrite sb_nb_0 by (rewrite upd4_bi_buf; exact Hnb).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  rewrite (wrap16_mod' nb), (Z.mod_small nb) by exact Hnb.
  rewrite shiftr_wrap16_0.
  rewrite bi_flush_eq0 by (rewrite upd4_bi_valid; unfold Buf_size; lia).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  f_equal. unfold Buf_size. lia.
Qed.

End Align.

Definition tsb_hA (s : deflate_state) (last : Z) : arr :=
  let nb := sb_nb s last in
  if ds_bi_valid s <=? 5 then arr_set (ds_pending_buf s) (ds_pending s) (wrap8 nb)
  else if ds_bi_valid s <=? 13 then
    arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land nb 255)))
            (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 nb) 8))
  else
    arr_set (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land nb 255)))
                     (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 nb) 8)))
            (ds_pending s + 1 + 1) (wrap8 (Z.shiftr (wrap16 last) (Buf_size - ds_bi_valid s))).

Definition tsb_hP (s : deflate_state) : Z :=
  if ds_bi_valid s <=? 5 then ds_pending s + 1
  else if ds_bi_valid s <=? 13 then ds_pending s + 1 + 1
  else ds_pending s + 1 + 1 + 1.

Lemma tsb_head_eq : forall s last, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2 ^ 16 ->
  bi_windup (send_bits s last 3) = upd4 s (tsb_hA s last) (tsb_hP s) 0 0.
Proof.
  intros s last Hbv Hbb. unfold tsb_hA, tsb_hP.
  pose proof (sb_nb_range s last) as Hnb.
  destruct (Z.leb_spec (ds_bi_valid s) 5) as [C1|C1].
  - rewrite send_bits_keep_eq by (unfold Buf_size; lia).
    rewrite bi_windup_eq1 by (rewrite upd4_bi_valid; lia).
    rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_upd4. reflexivity.
  - destruct (Z.leb_spec (ds_bi_valid s) 13) as [C2|C2].
    + rewrite send_bits_keep_eq by (unfold Buf_size; lia).
      rewrite bi_windup_eq2 by (rewrite upd4_bi_valid; lia).
      rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_upd4. reflexivity.
    + rewrite send_bits_flush_eq by (unfold Buf_size; lia).
      rewrite bi_windup_eq1 by (rewrite upd4_bi_valid; unfold Buf_size; lia).
      rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_upd4.
      pose proof (shiftr_wrap16_range last (Buf_size - ds_bi_valid s) ltac:(unfold Buf_size; lia)) as Hb1.
      reflexivity.
Qed.

Lemma tsb_hP_range : forall s, ds_pending s + 1 <= tsb_hP s <= ds_pending s + 3.
Proof. intros s. unfold tsb_hP. destruct (_ <=? 5); [lia|]. destruct (_ <=? 13); lia. Qed.

Lemma tsb_hA_len : forall s last, arr_len (tsb_hA s last) = arr_len (ds_pending_buf s).
Proof.
  intros s last. unfold tsb_hA. destruct (_ <=? 5); [|destruct (_ <=? 13)]; rewrite ?arr_len_set; reflexivity.
Qed.

Definition tsb_lenA (A1 : arr) (P1 len : Z) : arr :=
  arr_set (arr_set (arr_set (arr_set A1 P1 (wrap8 (Z.land (wrap16 len) 255)))
                            (P1 + 1) (wrap8 (Z.shiftr (wrap16 (wrap16 len)) 8)))
                   (P1 + 1 + 1) (wrap8 (Z.land (wrap16 (Z.lnot len)) 255)))
          (P1 + 1 + 1 + 1) (wrap8 (Z.shiftr (wrap16 (wrap16 (Z.lnot len))) 8)).

Definition tsb_tail (s : deflate_state) (A1 : arr) (P1 : Z) (buf : option Z) (len : Z) : deflate_state :=
  let A2 := tsb_lenA A1 P1 len in
  let A3 := if negb (len =? 0)
            then match buf with
                 | Some off => arr_blit A2 (P1 + 1 + 1 + 1 + 1) (ds_window s) off len
                 | None => A2
                 end
            else A2 in
  upd4 s A3 (P1 + 1 + 1 + 1 + 1 + len) 0 0.

Lemma tr_stored_block_eq : forall s buf len last, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2 ^ 16 ->
  tr_stored_block s buf len last = tsb_tail s (tsb_hA s last) (tsb_hP s) buf len.
Proof.
  ltac2:(KReplay.run1z (kr_t_TrSmallModel ()) [] "##Rqp%1p%2p'2g0000S10g006IS11g002hS12O1Q12Q12g00:GS13g00:bS14g00;>S15g00;\S16f3O1O2Q14Q!s2%g00==S17g00=[S18Q!s%'g00>@S19O1O1O1S1:!s,%;O2O2Q13!sh$5g00>eS1<f4O1O2g00@DQ!s4%g00@`Q17!ss$!sk$Q!sb%!sM$A=S1=Q12f!u%&3FS1>Q!uL$A[S1?g00C<S1@!s9%C\S1Ag00D:S1Bf4Q15O2O1S1CQ1!ul%0f5g00DWS1Dg00F<S1EQ1Eg00GTS1Fg00HlS1Gf7f1Q!u`$JDS1H!te&S1IO!u~%JiS1Jf5!v>%Jg00L?S1K!s7$1S1LO2S1Mg00L]S1N!u,%N5S1OQ1M!se$OYS1P!s3'Q9S1Q!s3$f0f5O6O2Q!tb$Q1FQ1Gf6f0Q!tF%Q1J!v[%Q1JQ1K!s2$1S1RO2S1Si203bufi213offn10112000021112100Q1Sn010!s#$20100S1Tg00RXS1UQ1PQ1TO1f4!w:&S5S1Vf6g00TSS1Wf6f3O2S1Xg00UoS1Yf6O1f5f4O5S1ZO3i221zpB0122Q1=!wO%3`S1[f5Q1Wf5f2O2S1\Q1Yf5O1Q15Q15O5S1]Q10Q!x;$Q1?Q!x1$Q!wp0Q1D!v&%f!us$!w6&!v}$^Q!vx$Q1OQ1^O1!u9$!s-$Q!s-$!vi1f0!vZ-!vN$_!v@7_!v@3`Q!v;&`!v;'Q!uf%31d!uf$3Q1AQ1Bf3!z#+a!u>$@!uM2f0!uL,6!uL$?!s+8g00WKS1bg00XmS1c!s<%f8Q1Wf8f5O2S1dO2Q1Yf8!uC%5!s'&g00ZMS1e!t2$d!sG&g00[dS1fg00]9S1gQ1Jf6O1!|y$H!s%7!}x&!s$,S1hO2O1O4S1iO2!v+$!t$$!si$9O1O2S1jO2Q!tG&iQ1jQ!t>%WS1k!zf$!tA$!sX&:O1S1l!sx'm!sx&j!st/n!st,mQ1nQ1fQ!u/$Q1K!so%S1oQ!td,p!sj&n!sj/q!sj,pQ1q!sj$!t[%oO1Q!tO,r!sc&q!sc/sO2!yq'rQ1sQ1Qf8!yf$6O6S1tO2S1u!x,;Q1bQ!w{+7Q1Wf7f4O2S1v!w{%7!w{1!ts'v!sB&!uc+!|5%!u[+w!wA+7!wA1x!sj,wQ1x!u_-!|;%!uc/y!sk&x!sg/z!sg,yQ1z!tO'L!tK-{!s^&z!s^/|!s^,{Q1|!tG-L!tC0}!sc&|!sc/~O2S20!}741Q20!}701S21!}7&21O1f5!}7%!w%1@g00^7S22Q12O1!|v+!s6'6Q1tQ1}!t;61}!t;1!tx&~!|t$23!wn/O3!}v,!~5+!~,'0Q1uQ!uE7S24!u4'4!u4;!tz00!tz;O2Q!t_45!#9M$8HS25!ta$!t#-8Q1t!uE&sf6!tF%!sa+2!#7O$f0O1Q!sa56!xE'!s+5XQ!#8G$!zd,4!zd+S26O!ud%Y!#3h'!x\%27!zT04!zT-S28!s[%27!sW/9!t/'R!t'+:!sN&9!sN/;!t#-R!s{-<O4S2=!uv&UQ2;!s[/>!#7m&!v-,S2?i241o!w>%401!w>%201Q2?i251bn0112501!y?%pB2125!#:V3a!y%,4!#80=!w43XO2!vS&!td/S2@!w='OQ2@!#:~$!s-$26O4O2S2A!yr'A!w5/O2S2B!s`-B!s`&BO1Q28!s`%C!s`'C!s`3D!s`-D!s`&DO1Q2:!s`%E!s`'E!s`3F!s`-F!s`&FO1Q2<!s`%G!s`'G!s`3H!#=^+2H!s`&!s-$Q!s-$f0f4!#=^$!vmF5Q1\!vm%5!vm3I!to-I!t5&I!{2/3!{2-J!u'%K!u''K!u'3L!st-L!st&L!st&!{P'3!{P0M!sy%N!sy'N!sy3O!sy-O!sy&O!to-Q1K!sy%S2P!tw+Q!s|%R!s|'R!s|3S!s|-S!s|&S!tw/2P!ts-T!su%U!su'U!su3V!#7[6V!#7[2W!sf'WO1f3!#5M35Q1@!#5J&!|E,!#5[&4!x~&2=Q2>Q1Qf6!xs'!#4H<!#E0'2J!#44'5!u2/S2XQ2M!#3K%X!s>/YQ2Q!s>&Y!s>/ZQ2TO4S2[!uh7[!#907UQ2Z!si,!uo'!#7Y+e!#39D!#Im$[!~v$!#6I'!#GT$!#F?12\!|F-\!xH&!s-$Q!s-$!|F,!sz%]!zQ'2Q2PO2S2]!#G#52]!#G#12^!x9'^!x9,V!|v$!w&&f4f3O5S2_!uV$FQ1Gf5f2Q!#M?'_Kf5f2f1f0O!x1$UQ15f!#K'$`lf2O1O6Q!#O5&aMf5f4f3f2O4Q!sx$i263HbbpB0126i273Hbv!s3$7i284last!s4$8i293len!s3$9!s+$0i2:1s!s1$:o").
Qed.

Lemma tsb_tail_pending : forall s A1 P1 buf len, ds_pending (tsb_tail s A1 P1 buf len) = P1 + 1 + 1 + 1 + 1 + len.
Proof. intros. reflexivity. Qed.

Lemma tsb_b0 : forall len, wrap8 (len mod 2 ^ 8) = wrap8 (Z.land (wrap16 len) 255).
Proof.
  intros len. rewrite wrap8_land255. rewrite !wrap8_mod', wrap16_mod'.
  rewrite Z.mod_mod by lia. symmetry. apply mod_pow2_mod_pow2. lia.
Qed.

Lemma tsb_b1 : forall len, wrap8 (len mod 2 ^ 16 / 2 ^ 8) = wrap8 (Z.shiftr (wrap16 (wrap16 len)) 8).
Proof.
  intros len. rewrite !wrap16_mod'. rewrite Z.mod_mod by lia. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma lnot_mod_mod : forall a n, 0 <= n -> (Z.lnot (a mod 2 ^ n)) mod 2 ^ n = (Z.lnot a) mod 2 ^ n.
Proof.
  intros a n Hn. rewrite !Z.lnot_eq_pred_opp.
  pose proof (Z.pow_pos_nonneg 2 n ltac:(lia) Hn) as Hp.
  replace (- (a mod 2 ^ n) - 1) with (0 - (a mod 2 ^ n + 1)) by lia.
  replace (- a - 1) with (0 - (a + 1)) by lia.
  rewrite (Zminus_mod 0 (a mod 2 ^ n + 1)), (Zminus_mod 0 (a + 1)). f_equal. f_equal.
  rewrite <- (Z.add_mod_idemp_l a 1 (2 ^ n)) by lia. reflexivity.
Qed.

Lemma tsb_b2 : forall len, wrap8 (Z.lxor (len mod 2 ^ 8) (-1)) = wrap8 (Z.land (wrap16 (Z.lnot len)) 255).
Proof.
  intros len. rewrite Z.lxor_m1_r. rewrite wrap8_land255. rewrite !wrap8_mod', wrap16_mod'.
  rewrite lnot_mod_mod by lia. symmetry. apply mod_pow2_mod_pow2. lia.
Qed.

Lemma tsb_b3 : forall len,
  wrap8 ((Z.lxor (len mod 2 ^ 16) (-1)) mod 2 ^ 32 / 2 ^ 8) = wrap8 (Z.shiftr (wrap16 (wrap16 (Z.lnot len))) 8).
Proof.
  ltac2:(KReplay.run1z (kr_t_TrSmallModel ()) [] "#$2ap%1p%2p%3p%4p'2g002hS10g00A=S11Q!s1$L?S12g00bkS13f0g00@`S14g00==S15g00=[S16g00>@S17O1O1S18Q15Q16!s%-!s?$O1S19O1S1:O1S1;O2S1<O2S1=O1S1>!t>%3FS1?!s1%[dS1@g00cKS1AQ13f0Q14Q!t',:!sx%BO2S1CO2S1D!sF-!t6$EO2S1FO2S1GO1Q!ss$]WS1Hg00JiS1IQ1IQ12f!ti$O1Q1EO2O1S1JO3i201zpB0120Q!v%$Q13Q!tT$Q1>Q1CO2Q!t#%K!s-$!sG$?Q10f0Q1JO3!s`4HQ!t<+0!u,%LO1S1M!tB$S1N!sl1!t;-2Q13f1Q!vG%OO1S1P!tM,!tR&Qf0!tA6L!s[$!sz-Q!tX%f0!tC&R!se$!s`'S1S!sc-!tu$!tD&T!sj5Q1=!sk&U!tR&V!tP3TQ!sw,A!s5$F!t\4f0!sd&W!sd'g00chS1X!tV'>!u;9A!s`&!u80!sT$0Q!sc&HQ1D!tr&Y!sf-W!vz'O!sg7!sa%U!sV-!ud%!wI$!w<$E!wA+W!s]1g00]9S1ZQ1Yg00dDS1[Q1EO1S1\!y62!sy%O!sr,S1]!tQ3Zf0Q1[Q1BO1S1^O2S1_!tc-ZQ1RQ1\O2S1`Q!sc6!u9$!tE/!s:$HQ1Zf1Q1^!u>+!sh$a!yT/!tL1;O1S1bO2S1c!sq-aQ1`!wv-db!t+'_!s},!s9'c!s9/0g00:bS1dg00;>S1ef0O2S1fQ11g00C<S1gg00eES1hg00ecS1i!u+&2!u+$S1j!x@&kf1O2S1lQ1iQ1\!s3%mO2Q1g!ts$gf0!s@$!uk'3Q!u<%n!se&o!t_$f2O2O3i211b!uC$1!zm$gQ1hQ!tG/!s`$p!s`&q!t:%rQ!t=0!sY03!tz&s!sY$f2O2!tt&2O2S1tO2!w6+!t?+iQ1jg00RXS1uf!#46$S1vO2S1w!t2/f0Q1tO2S1x!t?'o!t,%t!{&+!sy/pQ!sj%y!tv4sQ1uf!xs%S1z!sh&Q1x!sk3hQ1if2!sm&{!sa$^!s4&|!uu0!t_+nQ!sv+!ss6!si%b!si&}!v`3!t=$3!sh$S1~!t='zO2!tp;g00fDS20Q1vQ1B!su6~!yx$21!se&!s;&!tT'!t$$S2!t}820!wO'23!s}5Q20Q1z!tB$O2S24f0!t,%22f0!sq6!tn$;!tn224Q20!wL'25!sg&1Q25!sh,g00faS26!tZ&g00gCS27g00@DS28!tq+9Q1dQ1Ef1O2Q23O3Q25!tH$7Q28f3!}:&!sH$3O2!w836Q1uf5!sp&:O2S2;Q20Q2:!uV$S2<O2S2=!t&$!sZ%!sF,;!uv%>f1O2O3f1Q28f4!t=&!ur%=!uj+f0!tA,7Q1uf6!tA&?O2S2@!sy$?!sy+Ag00ggS2B!vm5>!ve1!s`+!t{$C!|n026!u='!v&%!s4+1dQ1BQ2:O2Q2<O3Q2C!vN+Q1uf7!ti&D!sT0D!vZ0if:Q1uf9!sQ&!s'$F!vD'2F!td$E!uF$S2G!v=+Q1uf8!sY&H!th&6!sO,I!tv'!s7%!tH$;Q2EO2Q2GO3S2J!ye$uf:!w+&!s\$K!u30;!t,&L!sD&M!sl'LO2S2N!u90>Q1uf!#=b$O2S2OQ2!vd$P!u:$Of1O2S2Q!u1-<!t&&R!t&&Sg008HS2T!tP$P!v?+2PQ2PO3ei222H1!wT$!#?9%!tY%RO2S2UQ2!#?B$2Q13f?Q1<O2O1S2V!sm&0f>Q2VO3S2WeS2XQ2Wg00hGQ18!tL&Y!td$eQ18!vI&e!s?&Z!s?'!zz$[pB1000!s+%S2\!sQ'8O2S2]g00hoS2^g00iK!t&%f1!yX$000i232Ha!u6$3S2_Q2]Q2^!sf'!t'$`!t'+!sI$ag00ioS2bfB!sG&c!sU%f!xY$`!sb'3fD!sF&dO2!tn1eg00j`S2ffC!sI&gg00kA!v2%Q1<Q1eO3S2hO1S2i!vH&DQ1ug00kZS2j!sI$A!t/&O2Q2d!|S%!t,%kg00l7S2l!tP+mQ2[g00:GS2n!tn,E!sD&oO2!zP$o!su&!sn'pg00l^S2q!sP+r!w<$!tm$2S2sQ2n!s7'3fF!sJ&t!wp%2t!sL$!st,ug00mES2v!sP+wQ2h!ui'AfG!#D7%e!u?,xg00mkS2y!sC&S2z!sY-3fH!s<$fH!sX,{Q1A!s=&S2|!sM&I!s6&}Q10p-0!#@5$nQS2~g00o1S30O1g00o]S31Q!s3%10=Q10!|+$32g010[S33Q1!sB%19S34g011]S35!s;'2HS36g012gS37Q37g013GS38g013gS39Q!sQ&Q36Q!sG$Q!sB$4KS3:!t`$156S3;!u%$;O2S3<g015YS3=g016@!sI%6!#C+$7O2S3>Q!sT&EO2S3?O3S3@O4g017FS3AO7g017fS3BQ37O1Q34!tO7Q!tf9Q!ta$Q3>g018HQ3?O4Q3AO7Q!st&g018oS3C!sb7f3O6O8S3DO8g019S!sJ,8O2S3Eg01:5f0f2Q!#3Y%B!#3Y&g01:gf0f!{7$BO3dg01;S!uY$ef1O3O4S3Fi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x!#4N$7i284__p!s4%8!xy%!#4^%1u!#ML&3GO2Q29f!yj'3H!~^-7!s+$8f0!#6b/JQ1ufI!#6b&3I!#6b$3JQ1hQ3Ig01<2S3KO2S3LO3fIf<fDO4i297__arith!tz$9i2:1r!s1$:i2;1q!s1$;i2<2H6!s2$<i2=2H5!s2$=i2>2H4!s2$>i2?2H3!s2$?i2@2H2!s2$@i2A6__sat!s6%Ai2B!s6%!sR%Bi2C!s6%!sn%Ci2D5heq_x!s5$D!#88+1hQ2OQ!u9%MO3e!#8=+n20021210!s#$211000!s'$i2E2b0!so$E!s+$1i2F2H0!sa$F!#8x'BQ2HO2Q2IQ2JQ!#;,+MQ!#:e'3MQ!#:?&SQ2XQ2WQ2YQ2\Q2_Q2aQ2cQ2eQ2gQ2kQ2mQ2pQ2rQ2uQ2wQ2xQ2zQ2{Q!~h%!~^-Q2~!~G$Q!~O&Q32Q!~>&!|8Y!}@%!xd$NQ3=Q3@!|A2Q3DO8Q3EQ3F!v+$!w8%!x:%6!z\%!zT4BQ!zJ$!z?@3LQ3J!yk$@fDO!s|%9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!wB-P!x^0Q2U!wKe!xT$!wH1g01<RS3O!w$&!#6j'=0!w=4g01=T!s<7>8S3PQ!#4E7Pf2O6g01>X!sC7O5O7S3QQ3QO6!wj@8!#Eo-f0!{x&RQ3RO3!w_+3IO1!wNu!}-K!s^$!}$&!|z,!sUH!~E$>!#4k%Sg01?<S3TQ2>O1O6!sC$=!sC&UQ3TQ2=!s>%!tp%UQ3SO3ei2G1H!tF$G!~B+Ef4!#JM'3KQ!#JM02A!vd$!#Iy1!sM-Q3K!#If-T!s9%!#HS%>!wI&Vg01?[S3W!t|1!sC%XQ3W!t|2XQ3V!vn'G!v?31!v?=}g01@;S3YQ1;Q1v!#F]/3!#Au$1S3Z!#F]'2Q3ZO3S3[eS3\Q3[!|D1bf6!#@%$3]!#Dq%6!#Dq18!sF&^!#Dq13_Q2ff7!sD&`Q!#DT'8Q1uQ!#DO'8!#DO&3^!#DO,3aQ2l!t%+bQ2[Q!#DE-9!s?&c!#DE$3c!#DE03dQ2q!sK+eQ!#D51:!s?&f!#D5$3f!#D503gQ2v!sK+h!#D0/;!#D033iQ2y!s>&S3j!#D'/<!#D'$<!sS,kQ1A!s=&S3l!sM&=!s6&m!#8E7!#3v0!#83GeO2S3nQ3=Q3<!#83'!#3:8Q2Zf!yW%9S3o!s/$!~l/!~Z/!#=8$!sj%Gi2H!#=-$!sc%Hi2I!s6%!#3^$I!s+$!#34$DQ!yn53]Q3_Q3`Q3aQ3bQ3dQ3eQ3gQ3hQ3iQ3jQ3kQ!v>%!v4%!#;Vu!v>%>!v>&S3p!#;N+!s^F!#<'&!#;xB!u3$f!zx'v!|2-127f0f=f!xi$!#B$$9!wFM!w<%!w25S3rO4O6Q1mQ3YQ1Ef1!wDf!zRa!vO%?!zGC!vA&EO2!zO,s!v/e!z;~!z;A!yf-p!y<Of1!y;1Q!y3ot!y3%|!y3$BQ1v!y4~!y4ON!y4JB!y4/u!v0eQ!|='yg01@hS3vf2!#gC%3O6Q1wQ!s8%^!s8+rg01AKS3wQ1p!|n&!vs&lQ3wQ1j!s;1!#lo$q!#lZ$1O2Q3v!s5%f1!sv%!sG%k!sG1k!sG+i2J2Hn!y<$Ji2K1!s1%KO3Q1=g01B0S3xf0Q1;!#=~&!#^=&0f!s3$3S3yeS3zQ3y!#=o24!#9m%{!z6&4!#=o1!#>7&|!#=o2}Q2ff5!sD&~!#=o+6!#=o/6!#=o'|!#=o,40Q2l!t%'41!#=o2!#>m%42!#=o$42!#=o043Q2q!sK+4!#=o/3^!#=e%^!#=e045Q2v!#?1&46!#=e/9!#=e347Q2y!#>y&48!sT,3ff:!sL,9Q1A!#>a&4!{/$13!#>C&4;!sV$o!z\e!y8%VQ3xQ1UQ1EQ!x653{Q3}Q3~Q40Q41Q43Q44Q45Q46Q47Q48Q49Q!to%!te&!#6QeS4<!th%DQ!z;%B!tgg!~+f!td%3Q1Y!#{e$3x!s1$EQ!u#'AQ1=!sA$g01BSS4=!$#&$!sF+GQ4=!#}I$!s9&i2L1!#Vi$LQ1Tg01C<!||%3o!sX%HQ1T!#i|$4=!s1%Q3s!tV+T!y$$g01D^!$$]+!}>1!#6;@g01E?!#@kSg01EcQ!#D>+8!tR$FF!$-,$3g01FdQ3n!#@Q&!#P_;Q2hg01GK!{\%!#6w&!wD/!u`%Lg01GhS4>!$,1'O6Q1MQ4>Q1L!s3%@Q1N!uE$IFS4?!s3$!s=&KO1Q4?!s-$O6g01Jc!#51$KAQ15!$1'&2g01K^Q1=O1O6i2M3le!#5`$Mo").
Qed.
