(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_TrSmallModel () := KReplay.lz_vm "##JcI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib4Init9Datatypes6option!sH/7Numbers7BinNums1Z!sf45Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1C!uz~ate;ds_bi_valid!tW@2!sD=8positive!sKI3!uI~tate9!uI%buf!w<>t!sB<3powC!x878eq_ind_r!xV82eq00!ws~!ws$set_pending!zk<4bool00C!sF<negb!ut=eqb!u<~tate?!u<-!wl$!t=t5Trees9put_short!t0|bi_windup!t0|send_bits!|hG!#33u6ZIface6wrap16!yM<4lnot!tL|8arr_blit!zX~tate>ds!zW~!t<3:!t<,!#5h~!#5h%window!~V=add!tTvTrSmallModel8tsb_tail!t6~odel6tsb_hA!t4~!t4,P!t4u9Send!t1$4upd4!y1~tate<set!#>?'!{W~!{W$!t:&!|ix!#31%7arr_se!#4:|5wrap8!#5_=and!sD<6shiftr!tk|4parrK!#@,:1!{y~odel;!{y$ead_eq!uy<7add_0_l!#;xz?tr_stored_block".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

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
Proof. intros. destruct s; reflexivity. Qed.

(* [comment removed for export] *)
Lemma sb_nb_0 : forall s, 0 <= ds_bi_buf s < 2 ^ 16 -> sb_nb s 0 = ds_bi_buf s.
Proof.
  intros s H. unfold sb_nb. change (wrap16 0) with 0. rewrite Z.shiftl_0_l, Z.lor_0_r.
  rewrite wrap16_mod'. apply Z.mod_small. exact H.
Qed.

Lemma shiftr_wrap16_0 : forall k, Z.shiftr (wrap16 0) k = 0.
Proof. intros k. change (wrap16 0) with 0. apply Z.shiftr_0_l. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)

End Align.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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
  ltac2:(KReplay.run1z (kr_t_TrSmallModel ()) [] "##Rqp%1p%2p'2g0000S10g001_S11g002AS12O1Q12Q12g002_S13g003:S14g003VS15g0044S16f3O1O2Q14Q!s2%g005_S17g006=S18Q!s%'g006bS19O1O1O1S1:!s,%;O2O2Q13!sh$5g007GS1<f4O1O2g0090Q!s4%g009LQ17!ss$!sk$Q!sb%!sM%iS1=Q12f!u%&:GS1>Q!uL$:aS1?g00<LS1@!s9%<lS1Ag00=JS1Bf4Q15O2O1S1CQ1!ul%0f5g00=gS1Dg00?VS1EQ1Eg00A8S1Fg00BZS1Gf7f1Q!u`$D<S1H!te&S1IO!u~%DaS1Jf5!v>%Jg00FAS1K!s7$1S1LO2S1Mg00F_S1N!u,%HAS1OQ1M!se$IoS1P!s3'KYS1Q!s3$f0f5O6O2Q!tb$Q1FQ1Gf6f0Q!tF%Q1J!v[%Q1JQ1K!s2$1S1RO2S1Si203bufi213offn10112000021112100Q1Sn010!s#$20100S1Tg00MBS1UQ1PQ1TO1f4!w:&M_S1Vf6g00OGS1Wf6f3O2S1Xg00PmS1Yf6O1f5f4O5S1ZO3i221zpB0122Q1=!wO%RSS1[f5Q1Wf5f2O2S1\Q1Yf5O1Q15Q15O5S1]Q10Q!x;$Q1?Q!x1$Q!wp0Q1D!v&%f!us$!w6&!v}$^Q!vx$Q1OQ1^O1!u9$!s-$Q!s-$!vi1f0!vZ-!vN$_!v@7_!v@3`Q!v;&`!v;'Q!uf%31d!uf$3Q1AQ1Bf3!z#+a!u>$@!uM2f0!uL,6!uL$?!s+8g00T4S1bg00U`S1c!s<%f8Q1Wf8f5O2S1dO2Q1Yf8!uC%5!s'&g00WJS1e!t2$d!sG&g00XkS1fg00ZJS1gQ1Jf6O1!|y$H!s%7!}x&!s$,S1hO2O1O4S1iO2!v+$!t$$!si$9O1O2S1jO2Q!tG&iQ1jQ!t>%hS1k!zf$!tA$!sX&:O1S1l!sx'm!sx&j!st/n!st,mQ1nQ1fQ!u/$Q1K!so%S1oQ!td,p!sj&n!sj/q!sj,pQ1q!sj$!t[%oO1Q!tO,r!sc&q!sc/sO2!yq'rQ1sQ1Qf8!yf$6O6S1tO2S1u!x,;Q1bQ!w{+7Q1Wf7f4O2S1v!w{%7!w{1!ts'v!sB&!uc+!|5%!u[+w!wA+7!wA1x!sj,wQ1x!u_-!|;%!uc/y!sk&x!sg/z!sg,yQ1z!tO'L!tK-{!s^&z!s^/|!s^,{Q1|!tG-L!tC0}!sc&|!sc/~O2S20!}741Q20!}701S21!}7&21O1f5!}7%!w%1@g00[HS22Q12O1!|v+!s6'6Q1tQ1}!t;61}!t;1!tx&~!|t$23!wn/O3!}v,!~5+!~,'0Q1uQ!uE7S24!u4'4!u4;!tz00!tz;O2Q!t_45!#9M$\fS25!ta$!t#-8Q1t!uE&sf6!tF%!sa+2!#7O$f0O1Q!sa56!xE'!s+5XQ!#8G$!zd,4!zd+S26O!ud%Y!#3h'!x\%27!zT04!zT-S28!s[%27!sW/9!t/'R!t'+:!sN&9!sN/;!t#-R!s{-<O4S2=!uv&UQ2;!s[/>!#7m&!v-,S2?i241o!w>%401!w>%201Q2?i251bn0112501!y?%pB2125!#:V3a!y%,4!#80=!w43XO2!vS&!td/S2@!w='OQ2@!#:~$!s-$26O4O2S2A!yr'A!w5/O2S2B!s`-B!s`&BO1Q28!s`%C!s`'C!s`3D!s`-D!s`&DO1Q2:!s`%E!s`'E!s`3F!s`-F!s`&FO1Q2<!s`%G!s`'G!s`3H!#=^+2H!s`&!s-$Q!s-$f0f4!#=^$!vmF5Q1\!vm%5!vm3I!to-I!t5&I!{2/3!{2-J!u'%K!u''K!u'3L!st-L!st&L!st&!{P'3!{P0M!sy%N!sy'N!sy3O!sy-O!sy&O!to-Q1K!sy%S2P!tw+Q!s|%R!s|'R!s|3S!s|-S!s|&S!tw/2P!ts-T!su%U!su'U!su3V!#7[6V!#7[2W!sf'WO1f3!#5M35Q1@!#5J&!|E,!#5[&4!x~&2=Q2>Q1Qf6!xs'!#4H<!#E0'2J!#44'5!u2/S2XQ2M!#3K%X!s>/YQ2Q!s>&Y!s>/ZQ2TO4S2[!uh7[!#907UQ2Z!si,!uo'!#7Y+e!#39D!#Im$[!~v$!#6I'!#GT$!#F?12\!|F-\!xH&!s-$Q!s-$!|F,!sz%]!zQ'2Q2PO2S2]!#G#52]!#G#12^!x9'^!x9,V!|v$!w&&f4f3O5S2_!uV$FQ1Gf5f2Q!#M?']@f5f2f1f0O!x1$UQ15f!#K'$^kf2O1O6Q!#O5&_Lf5f4f3f2O4Q!sx$i263HbbpB0126i273Hbv!s3$7i284last!s4$8i293len!s3$9!s+$0i2:1s!s1$:o").
Qed.

Lemma tsb_tail_pending : forall s A1 P1 buf len, ds_pending (tsb_tail s A1 P1 buf len) = P1 + 1 + 1 + 1 + 1 + len.
Proof. intros. reflexivity. Qed.

(* [comment removed for export] *)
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
  intros len. rewrite Z.lxor_m1_r. rewrite !wrap8_mod', !wrap16_mod'. rewrite Z.mod_mod by lia.
  rewrite Z.shiftr_div_pow2 by lia.
  rewrite <- (lnot_mod_mod len 16) by lia.
  set (x := Z.lnot (len mod 2 ^ 16)).
  (* [comment removed for export] *)
  rewrite <- !Z.shiftr_div_pow2 by lia. rewrite <- !Z.land_ones by lia.
  apply Z.bits_inj'. intros n Hn.
  rewrite !Z.land_spec, !Z.shiftr_spec, !Z.land_spec by lia.
  rewrite !Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec n 8); cbn [andb]; [|rewrite !Bool.andb_false_r; reflexivity].
  rewrite !Bool.andb_true_r.
  destruct (Z.ltb_spec (n + 8) 32), (Z.ltb_spec (n + 8) 16); cbn [andb]; try lia; reflexivity.
Qed.
