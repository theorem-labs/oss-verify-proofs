(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeL1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflSafeL1 () := KReplay.lz_vm "##[iI99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!tMf=RefDeflSafeL15CHAIN!tD,4Init5Logic2ex!t@w6!t@$W!tA:q!tAi!w&09ds_w_sizeC56Stdlib6ZArith6BinInt1Z3powK!wA?2!sD=8positive!sKI3!tS<2le!tR@1!v8zmask!v8=sub!tFg6ZIface7arr_len!uAt7ds_prev!t#xhead!t#t<ds_hash!zX$!{u83and00!yF>t!w`sge!syh9!u^&Lz:slide!u^$!~P9or!uX>4landC!s^78eq_ind_r!sb<>pow_pos_nonneg!tL84True!tN>:pow!sf&K!sf19Datatypes4list01I4!sj&9micromega:ZM!s1';!t#%!vm$!#83-!sr80K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_soundK!#;5:1!va=bool00K!sFA1!tZA=!tZ0C!yQ<4find!z6@2!ypF8!wHI3!x:E2!um<6option!sH4!#@C+!#;nt8set!#9Tx!t$$!#9Uj!#6u+?!#6u+_loop!#58;6to_nat!sF=modulo!#>]<leb!sC<9mod_small!sI<8leb_spec!{m<8BoolSpec!{q?lis!z`9!#7&:2!zhD5Psatz06!sOK!zp=3nat!sEC1!t5K4!|J>3Pol01!#Dr?3!vBN1!~n@3!#FkF!#79I1!#3bE5!#3;D4!sIE7!v<>N02!#B-m6wrap16!sxn:!sx%_mo!#EchFillWinModel3shm!#6O73and01C!}0<and!~_=3ltb!#CE76eq_sym!#:-'4Bool!s'$=andb_true_iff!#4F<leb_l!#O7<6ltb_lt!tK<i!#=%:or01!s|=eq_d!#4Z36Specif7sum!#=I$!tD83not!tA<!#<KF7!sJF3!#Fe75False!#T{v>land_wmask_!#P7i!zU0C!#:f1_ge!#:J=of!#:j64Znat5Z2Nat2id!uzu=!tr-eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition CHAINW (s : deflate_state) (BH BP : Z) (WS : Z -> Prop) : Prop :=
  (forall h, 0 <= h < ds_hash_size s ->
     arr_get (ds_head s) h = 0 \/ (1 <= arr_get (ds_head s) h <= BH /\ WS (Z.land (arr_get (ds_head s) h) (ds_w_mask s))))
  /\ (forall q, WS q ->
     0 <= q < ds_w_size s
     /\ (arr_get (ds_prev s) q = 0 \/ (1 <= arr_get (ds_prev s) q <= BP /\ WS (Z.land (arr_get (ds_prev s) q) (ds_w_mask s))))).

Definition CHAIN (s : deflate_state) (BH BP : Z) : Prop := exists WS, CHAINW s BH BP WS.

Lemma CHAIN_mono : forall s BH BP BH' BP', BH <= BH' -> BP <= BP' -> CHAIN s BH BP -> CHAIN s BH' BP'.
Proof.
  intros s BH BP BH' BP' L1 L2 (WS & H1 & H2). exists WS. split.
  - intros h Hh. destruct (H1 h Hh) as [E|[B W]]; [left; exact E | right; split; [lia | exact W]].
  - intros q Hq. destruct (H2 q Hq) as [R [E|[B W]]]; (split; [exact R|]); [left; exact E | right; split; [lia | exact W]].
Qed.

Lemma CHAIN_same : forall s s' BH BP,
  ds_head s' = ds_head s -> ds_prev s' = ds_prev s -> ds_hash_size s' = ds_hash_size s ->
  ds_w_size s' = ds_w_size s -> ds_w_mask s' = ds_w_mask s ->
  CHAIN s BH BP -> CHAIN s' BH BP.
Proof.
  intros s s' BH BP E1 E2 E3 E4 E5 (WS & H1 & H2). exists WS. unfold CHAINW. rewrite E1, E2, E3, E4, E5. exact (conj H1 H2).
Qed.

Lemma CHAIN_heads0 : forall s BH BP,
  (forall h, 0 <= h < ds_hash_size s -> arr_get (ds_head s) h = 0) -> CHAIN s BH BP.
Proof.
  intros s BH BP H0. exists (fun _ => False). split.
  - intros h Hh. left. exact (H0 h Hh).
  - intros q Hq. destruct Hq.
Qed.

Section Pow2.

  Lemma land_wmask : forall k x, 0 <= k -> Z.land x (2 ^ k - 1) = x mod 2 ^ k.
  Proof. intros k x Hk. rewrite <- Z.land_ones by exact Hk. unfold Z.ones. rewrite Z.shiftl_1_l. reflexivity. Qed.

  Lemma land_wmask_range : forall k x, 0 <= k -> 0 <= Z.land x (2 ^ k - 1) < 2 ^ k.
  Proof. intros k x Hk. rewrite land_wmask by exact Hk. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia. Qed.

  Lemma land_wmask_sub : forall k x, 0 <= k -> Z.land (x - 2 ^ k) (2 ^ k - 1) = Z.land x (2 ^ k - 1).
  Proof.
    intros k x Hk. rewrite !land_wmask by exact Hk.
    replace (x - 2 ^ k) with (x + (-1) * 2 ^ k) by lia. apply Z.mod_add. apply Z.pow_nonzero; lia.
  Qed.
End Pow2.

Lemma insert_string_eq : forall s str,
  insert_string s str =
  (let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) in
   (set_head (set_prev (set_ins_h s h) (arr_set (ds_prev s) (Z.land str (ds_w_mask s)) (arr_get (ds_head s) h)))
             (arr_set (ds_head s) h (wrap16 str)),
    arr_get (ds_head s) h)).
Proof. intros; reflexivity. Qed.

Lemma CHAIN_insert_string : forall s str BH BP k,
  CHAIN s BH BP ->
  ds_w_size s = 2 ^ k -> 0 <= k -> ds_w_mask s = ds_w_size s - 1 -> arr_len (ds_prev s) = ds_w_size s ->
  arr_len (ds_head s) = ds_hash_size s -> 0 <= ds_hash_mask s -> ds_hash_mask s = ds_hash_size s - 1 ->
  0 <= str < 2 ^ 16 ->
  CHAIN (fst (insert_string s str)) (Z.max BH str) (Z.max BP BH)
  /\ (snd (insert_string s str) = 0 \/ 1 <= snd (insert_string s str) <= BH).
Proof.
  intros s str BH BP k (WS & H1 & H2) Ews Hk Ewm Lp Lh Hm0 Ehm Hstr.
  rewrite insert_string_eq. cbv zeta. cbn [fst snd].
  set (h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))).
  pose proof (update_hash_range s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) Hm0) as Hh. fold h in Hh.
  rewrite Ehm in Hh.
  assert (Ew16 : wrap16 str = str) by (rewrite wrap16_mod; apply Z.mod_small; lia).
  pose proof (land_wmask_range k str Hk) as Hslot. rewrite <- Ews, <- Ewm in Hslot.
  split.
  - exists (fun q => WS q \/ q = Z.land str (ds_w_mask s)). unfold CHAINW.
    cbn [ds_head ds_prev ds_hash_size ds_w_size ds_w_mask set_head set_prev set_ins_h].
    change (ds_hash_size (set_head _ _)) with (ds_hash_size s).
    change (ds_w_mask (set_head _ _)) with (ds_w_mask s).
    change (ds_w_size (set_head _ _)) with (ds_w_size s).
    change (ds_head (set_head _ ?a)) with a.
    change (ds_prev (set_head (set_prev _ ?a) _)) with a.
    split.
    + intros h' Hh'. rewrite arr_get_set. unfold arr_inb. rewrite Lh.
      destruct (Z.eqb_spec h h') as [<-|Hne]; cbn [andb].
      * replace ((0 <=? h) && (h <? ds_hash_size s)) with true by (symmetry; apply Bool.andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        rewrite Ew16. destruct (Z.eq_dec str 0) as [->|Hnz]; [left; reflexivity | right]. split; [lia|]. right. reflexivity.
      * destruct (H1 h' Hh') as [E|[B W]]; [left; exact E | right]. split; [lia|]. left. exact W.
    + intros q [Hq | ->].
      * destruct (H2 q Hq) as [Rq Pq]. split; [exact Rq|].
        rewrite arr_get_set. unfold arr_inb. rewrite Lp.
        destruct (Z.eqb_spec (Z.land str (ds_w_mask s)) q) as [<-|Hne]; cbn [andb].
        -- replace ((0 <=? Z.land str (ds_w_mask s)) && (Z.land str (ds_w_mask s) <? ds_w_size s)) with true
             by (symmetry; apply Bool.andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
           destruct (H1 h ltac:(lia)) as [E|[B W]]; [left; exact E | right]. split; [lia|]. left. exact W.
        -- destruct Pq as [E|[B W]]; [left; exact E | right]. split; [lia|]. left. exact W.
      * split; [lia|].
        rewrite arr_get_set_same by (rewrite Lp; lia).
        destruct (H1 h ltac:(lia)) as [E|[B W]]; [left; exact E | right]. split; [lia|]. left. exact W.
  - destruct (H1 h ltac:(lia)) as [E|[B W]]; [left; exact E | right; exact B].
Qed.

Lemma slide_hash_eq : forall s,
  slide_hash s = set_prev (set_head s (slide_hash_loop (Z.to_nat (ds_hash_size s)) (ds_head s) (ds_hash_size s) (ds_w_size s)))
                          (slide_hash_loop (Z.to_nat (ds_w_size s)) (ds_prev s) (ds_w_size s) (ds_w_size s)).
Proof. intros s. unfold slide_hash. destruct s; reflexivity. Qed.

Lemma CHAIN_slide_hash : forall s BH BP k,
  CHAIN s BH BP ->
  ds_w_size s = 2 ^ k -> 0 <= k -> ds_w_mask s = ds_w_size s - 1 -> arr_len (ds_prev s) = ds_w_size s ->
  arr_len (ds_head s) = ds_hash_size s -> 0 <= ds_hash_size s ->
  (forall i, 0 <= i < ds_hash_size s -> 0 <= arr_get (ds_head s) i < 65536) ->
  (forall i, 0 <= i < ds_w_size s -> 0 <= arr_get (ds_prev s) i < 65536) ->
  CHAIN (slide_hash s) (BH - ds_w_size s) (BP - ds_w_size s).
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflSafeL1 ()) [] "#%]rp%1p%2p%3p%4p%5p'2g0000S10g001QS11Q!s%$g001oS12f3f2f1O3g003GQ11p-0pB1000!s2/g003aS13f5f4f3f0O4i202WSpB0120g005:S14!s|%5TS15f5O1g006oS16g007LS17g007jS18g008OS19O1O1S1:f2O2!tM$94S1;g009PS1<f3O2S1=Q!s|'9nS1>f7!s|$;IS1?Q15f7O1Q17Q!sq$2O3!sS+;fS1@!s1%=9S1Af8O1O2Q15!s/$!sN&Q!sI'>RS1Bf!sj$g00?kS1C!s4$3Q1;Q1<Q1Cf:!sf%1g00AIS1D!s@%f0O2S1Eg00AdS1Ff0Q1Cf<!tZ$2Q!sK'g00B@S1G!t@$Bf=O1f1O3S1HO2Q1FQ1H!u8$8!s%R!v[$!v_%I!s1'!s$5S1JO2O2!x2%i211ipB112!xp%DQ1EQ!u+%5f=!u+2Q!u#&Af>!u#'K!u#&KQ!s|/!sw'2g00CSS1Lf=O1Q1?f<!s}+Q1?f;!t3,3!s_+!s+Jf!zI0Q13f7f6f5f0O4!t~$!uB1!x&%2!x:$DlS1M!x\'!wH':!uG'NQ1<O3!sc$!ul%!y`%Q1NO2!s6$Nf9O2O2f3g00EFS1OQ1NQ1>!x|%!t3%!vy'21h!v$$2Q11f2f0O1!s~-<f1O2S1PQ1Ff1Q15!sg&2Q!tk3A!tk,Q!tk;Q!tk&Qf8!tk%Q1OQ1Q!tf2!th,31q!th$!{\+5f!sn$6Q1:f6!|E%!tr$7O2S1R!sL'>f;!x6$Q15!s0%!|u3!|M%Q1A!{X%Q15!s/$!sD2B!xq'C!s/$!|a->!|a&!x'2@!zG:BfA!v9'S!zG&S!zG8!{@3A!{@<B!sw'T!sw&T!{@9Q1LfA!{;%@!sx+Q1?f?!t-,!{;Y!ur2;!y,:Bf<!ty'U!y,;U!y,&Uf;!y,$5!y,$UQ1>!#4@%1!uP2!zh$5!zh/!z^,=!z^<!#4m'V!tW;V!tW&V!tW&6!tW$VQ1>!s}&!z^0!zY3<!zY+9!zY-:O2S1W!zY,>!zY+>!zYA?!zY'?!zY7@!zY'@!zY1A!zY9C!zY<D!v4'X!y`&X!zYHD!zY<E!sw'Y!sw&Y!sw6g00EdS1Z!sZ$!vR$A!u,&F!#:;'[i241zpB0124g00FBS1\!sP$Q!s-&O2S1]!sX%Q1!w-$^!w;&BO2S1_!sA'!t-$C!tQ0000S1`!u1'!sb$ag00FjS1bg00GFS1cQ1:fDf1O3pB0000i252Ha!t]$5S1dQ1aQ1b!sh'!t1$DO2S1e!u_05S1fQ1^f2f0f9O2i261!si%6S1gQ1^!tq'!s\%!s=$hg00GjS1ig00HJS1jO1g00I6S1kQ!s3'VS1lQ11!s3$J4S1m!s3+RS1ng00K6S1o!s;'KaS1pg00L@S1qQ1qg00L`S1rg00M@S1s!#>[$MkS1t!wI$<O2S1ug00NNS1vQ!s<&!vC$wO4g00O5S1xO7S1yg00OUQ!t9&Q1rO2S1zg00P7f0f2g00PiS1{g00QCS1|g00QcS1}O2!{5$|g00RCf0f!y_$}O3dg00Ro!tR%f1O3O4S1~i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9Q1^f0i2:7__arith!s<$:i2;6__sat4!s6$;i2<!s6%3!s6$<!s<%Q1]Q1`Q1dQ1fQ1gQ1h!tZ$i!w>$Q!wF,SNS20Q11f1O2S21Q!wF,SlS22!v-,pQ!w7$Q1rQ1n!s=9s!t1$ug00TPS23g00U7S2!~K%9O2S25O4Q!w4$26g00UZS27Q1qO1Q26O8Q1zQ1~!v9%!v,%!u|%i2=4__x1!z&$=S28!sv$EQ1P!z[-=S29f0fEf:O2!vE%!u}%!v1/O4!~L&f7O6!zl'!~]&g00V<!#HE:Q13Q1LfF!#9s$EQ15fFO!vN$:Q1?fD!s7-;f0O4!#H]$f>Q1ZQ10g00VVg00X0fEg00YJS2<g00ZhS2=Q1CfEO!vg$BfEO1!s6&Q15!s=$4O2Q2<Q2=!s7'!#4D&!s6&!sN-S2>Q10Q13f0Q2:Q2;f?O4i2>1d!t\$>!#5M2JO2O2S2?!tr$1g00[HQ1|!s1&hS2@Q15fGO!y-&AQ1?!#:2$G!#7;$<n010!s#$20000S2B!#3?$Q17Q1IO1S2CO2S2D!#5`%4Q11f0!t/%Q!t&%HO1f!tQ$EQ1?f2!s9&!t&6O3!#66'\EQ2BQ2Dg00\hS2F!tr-g00]JS2GQ1;!s<-!#<9'!u,%2AO3Q2EQ1|Q!sP+IO1f3!sP%3!s6&!#8Z/|!|'$Q1?f5Q15fK!uv:!#Jf%2HQ2DO2O2f1!t-&JO1f4O2!#87$Q!v5%IQ!#8,&!s7$!zJ&2DO2S2J!#8#/2K!#7C&c!se%!#7k+!#7e%2L!#7e/2D!#7[12M!#9Z%JO2S2N!tH+f!#Jg&!#8A&L!y$%O!tN1P!tN/fM!tM5Q!#945M!#;j15S2R!vq+f!~i$SQ1Ff9!zF$S2T!w6-?f:Q15fP!|^%U!vu&U!vu'8!sk&;O2S2VQ1Ff<!sk&WQ1^f6f0fFO2!#:6%2X!#:6,!th$Q!th&!sD$Y!zZ$!#T4%]nQ1jg00^Ng00_:S2!{~&_cS2[!s1%`LS2\Q!s%'g00`kS2]O1O1S2^O1!yy%Z!{I$[!s+$^!s7'g00aJ!s-%b3!s-&T!#Ae%!sS'\Q!sr$2O3!s8']O2O3O3O3g00c2O2!#7e&O3!#7g,c^S2_!sU$0Q1!|a&`f!s5'3O2O4S2a!#7~&Q!#7y9!#88:yQ!#7I&!#8CAQ1vQ2!#UN%d<!uQ&S2b!#8@%O8!so+!#9KV!#9;%8!s~+cQ23Q!#9F,d!t,a5Q!#>[+JO2!s}&!szacg00daS2eQ!u|+!sw'g00eHS2f!#<LVQ23g00elS2g!u1&2cO3S2h!t2'!tdAhQ1vg00fO!st$wg00g2Q1IO1O3S2i!wt'7O8!s$%!#=':!#<{$i2?4__x!|}%?i2@4__x!#7U$!#IS$!s%%!}9&f3!~s'Q1;f2!#9P$jQ1Ff2!w<$!#8u%4f5!#L@%!~o'4f5O2S2k!~j&k!~j&!#4W-!s+212=!s+$?!s+$@f0!~]&RO2Q15fUO1f?f1f:f2fHO7!#>o-i2A2H!u9%Ai2B2H!#5?$Bf1f0O2n20!#8F&12!s/&!#?I-i2C!#Bj$5!s6$Ci2D!s6%6!s6$Di2E1H!sw$E!#OY$Ff4!#8s%O2Q2IQ2KQ2LQ2MQ2NQ2PQ2QQ!#68$2SQ!#5|/<O2Q2JO2S2lf8Q2VQ2WQ2XQ2Y!#Ci2Q!#H+%!~_,!z4[Q1u!yyH!~j&!yb,!yZ;Q2lf0!#C30012A!w6O!w+%!vz%!vu,i2F1bn200212F!s[%211000!s'$i2G2b!sl%G!s+$FO3g00gPQ2B!}Q$hb!s0$O6!zO%g00j8S2m!#?=-2BO3S2nei2H2Hm!tH$Hi2I1!s1%I!|x$?Q2n!zO-Ig00kMS2oQ!#Bh1C!#@'$O2S2p!#UA2!#D'%CfH!#9\$qQ1BfHO1!s9&!#Ak&4f!}u$r!#Uc92rO2Q1;Q2rQ1?fG!#BI'O2O2fAQ1O!s@$>!s;&!#WH7@!#WH8!sm&S2s!u0:!sI%1Q1A!t~-!u,2t!u,;t!u,&tQ1?fF!u,7t!u,2!#Wv21Q2p!#F`$!#F['khS2uQ2@!#aF%g00lFS2vf!vr'!uF%wQ!x_%!t|$!#V^&H!#Ue%2xO2Q2x!#D10!sJ$M!#Fi+<O3S2y!uL4f0O2S2zQ1;f0Q1?fH!#EJ'!uM$BQ1Of0Q1>!s:&!wS&!#F~%lcS2{Q1|Q2wQ1}!uI$|!t,$4!s;$u!|C%Q1}!vm&4Q1|f!s6'!s3$1!s3$S2|O2S2}!#74&DQ2|!sG&0!sG$!#73%!sz$2!#Go$}!#_C&S2~Q2}!sF,3!#RR'!sF%g00m?!tX%f0!}w0!s-%0i2J2b!uK%Ji2K2b!#OA$KS3!#J@$|Q2~!x/$J!s+$KS31f0!wx&2O2S32Q2vf2Q1C!vC%S33Q2o!t_&3!ue/Q33!s4&!#[='!u+%@!vH/2j!#:4+!s=&!sL'!ur434Q2j!sF,!ur7`!ur?!~~%i2L1n!s1$LS35!tl&34!#3-$!s+$LS36!y\$f3!#I5%GO2S37!#I5+HO2S38!#F[/I!#;\2S39!#I5/J!#I533:!#I55!#]y25S3;!#9r'f5O2S3<Q1Ff5Q1CfL!wI%=!sD&6O2S3>f4Q1RQ1Ff8Q1CfO!sI%?!#Ho&C!#Ho'3@!#Ho2N!}6$3A!#Hr%3BQ28Q29f0f;!#>~$!#8}1B!#8E%!#8}GO!#Xq$E!x~4v!|H0F!#@'%3C!y/'F!y/1v!y/6DQ3C!sF,!y/6n@!y/E!y&'!tp'3D!y&1Ff0f3Q1CfJO1Q37Q39Q3:Q!wd%3<Q3=Q1Ff6Q1CfM!w:%G!wP%3?Q3@Q3B!uo'!#>b1!#J_%`f!#>m'O4S3H!#JSB!#GzE2c!#Hq&3I!#Gu'3I!#E/B!s+$?S3J!u#'Ff0!#T~'f!z\1!#Cp%S3K!#<<$RO1f;f2!xZ&!yBdO4!s0,!xN&1}Q2wO3g00n`S3L!s9&1|!#;J,|!#8T$!#9;$J!#9;-JO1f3O3S3MO2Q3M!#VF13!#ud:3!#ud%3NQ1?fI!#Dc'S3OO2O2fCQ1O!sC$>!s>%!#90,F!#;H-!#Yt%I!ta/IO1f2O3S3PO2Q1?Q3P!#:3'!#X83!sY$MQ!#:x'!#:i&!tU-!#:^$!tT34f>!|D'!vD'3P!uc;P!uc&PfH!#;]'!sU$!#;^/!sp-M!sp;M!sp&M!#5t$!vF&M!tp0!w~2!vA&K!vA/KO1f4O3S3Q!vA&QQ!#[S<3R!t\;R!t\&RQ1?fJ!si+!th$D!th$RQ1>!s;&!s?$f0!uY'!#z%&!x:%<!wO&!u-5M!#?K$Q1?!#oE$M!ts:S!ts;S!ts&SQ1?fL!si+S3T!t_$F!tv$SQ1>!s>%O!#@20o<S3U!te6LO!#kU%3VQ1?!#eR%L!tj:W!tj;W!tj&WQ1?fK!si+!tg$E!tg$WQ1>!s;&1O2Q!#a[$!tK'!#a,+!s8+!#g-'!tZ%3VO3!vg,!sI&!#ae,N!s^4N!u:%!~V-1!uW,!#]]$3X!|V6<O3!#a['O!s|+\!#^~%S3Y!#>&+NO!#`90OO2S3Z!#>&2[!#>&/P!#>&4\!#>&5P!#>&4]!~6$VQ1Ff;!#6O%O2S3^!uZ'!uR'S!x'&O3f:!tw&=O2S3_Q1Ff>Q1CfU!s`%`!#>7&I!#>7+a!#>72TO2S3bO!#`'&3cQ!#:G61!#:2b!#Q~/!#Z~^!#RE%!#\q'3d!#^iH!#ZU$1uQ25O3Q2e!t],!#YfDS3e!sc$;!#K#$!y'&f!z>-?!#GK%!w]$!y5/!#;q$S3f!~s%XO1f8fC!#;k5!#T-Q!#Wq,!y,&O!|V%YQ3[Q3\Q!ye+!yW,<!tl$S3gf:Q3_Q3`Q3aQ3c!#WaC!#WJC!vk-!#Vs;3g!#Vs&S3h!une!#Ve;!sO$!#V_'!#9@+LO1f5O3S3if0O6i2M1E!st$M!$3t1!#5H&!$3/%3Q!#He$!#8u%Q!#8u/!s]6i!s]&ifK!#5s,i!#5s,!#94;!tz,MO1f6O3S3jO!#;<$jQ!#9G=k!#7[:k!tZ&kQ!#99/k!#991f0!s_2!tV+NO1f7O3S3l!sp&l!#my$fHQ1O!sM,OO1f8O3Q1>!zC%O1!#8M%P!ss/PO1f9O3S3m!#8^-PO1Q!s8$1FQ3m!#7a'!v4&!sD'!#8j'Q!sx/QO1f:!#S;$!#8x,R!sI/RO1f;O3S3n!t1&n!sI&O!#?d2!#94%!s_'TO1f=O3S3oQ15fT!wA:p!wA;p!vO&pQ1?fS!si+S3q!v^$M!wO$pQ1>!s>%!wO&!#:5&S!u9/SO1f!}m$rO2g00oVS3sQ!te-g0106S3t!#@>&!s@+3S3ug010VS3vQ3u!~}%!sM'!t,+UO1f>O3Q!#eu$O3S3wQ3vQ3w!zh0!v8-VO1f?O3S3xQ15fV!uM%y!v#;y!v#&yQ1?fU!sX+!ue$O!u|$yQ1>!s;&!#BX1!t/+3S3zQ!#@l+!t[-WO1f@O3S3{Q15fW!t[%|!#5>%}!t^6|!t^&|Q1?fV!s[+O2O2S3~fP!ta$|Q1>!s>&1S40O2S41!#>a%TO2S42!#>a+!#v#%!#<='VO!#Ub243!#>^/W!#>^344!#>^5W!#>^345!uB$_Q1FfBQ1CfY!ud$46!v56ZO1fC!xC%Z!sL%7!#>o$A!u,&DO2S48Q1FfEQ1Cf\!sK%9!#>o&P!#>o'4:!#>o2[O2S4;!#>o'4!#G8$!#>r4!#Q~d2e!#Q~,4=!#>uB2!#>HJh!#>=Q!s+$?S4>!u`'4Q11f0f1O3S4?!#]/&1Q1?f2!$$b$!#>C7!#S6%4@!#>I$_!~C/_O1fHO3S4Af8f;O4!#>]3!#SJS!#:y'3vQ3zO1g010oS4BQ3}Q41Q2oQ3~Q40Q42Q43Q44Q!yv+46!|C247!|C%47Q1?fY!yl+!}d$AQ48Q49Q4:Q4<p-0!vB'!#Ds5!#{TBg011I!x#84=O6!xmN!sH;f!tD;m!s?7f5O6!#FVF!#|[+!#FX,!#rLV!#{N$!w;%O2!t%$!#yTK23!#F`%2bQ2cO3!#yH1!{GG!s+$@i2N4__p!#gB$NS4C!xB04?g012Q!#`-%2jQ1Df5!#yM$4O!$Bk,!#?0&?f3f4O2S4D!yY&DQ1?f5!sS%O!#yA8!#y;1!s+$NS4Ef0!zS0AO2f^!|W'!|F%f@!#yK0!|HU!#U=&?!#8h%!wU,S4FQ11fQQ1O!#6i/XO1fAO3S4GQ!#IV$O2f0O2O!v_%4!sw&3b!sc/4G!#V$,!t/,H!s]41OQ3{Q1?!sf$!sO,IO2!su$f0!sV+3L!sV$!u'&!t9&4GQ!s{0!sK&>!sK2!t~/f7Q4FfHO6Q3bfJO!$KE$?Q3{Q3bO2Q4IO2g012nS4JfTQ3{fIO3O6!tG&!sW%!t,$fHO6O4O3i2O3Hne!t'$O!#xs$P1si2Q1e!wR$12P01021112Q1112Li2R2s!wZ%Ri2S1L!sa$S!#LZ&3rQ!#Ra'3UQ3g!#=z41<O2S4K!#<=%!#BP-1<!#BP/Q1{!v-$!sV$L!#63%S!#J|21!#J|&0!#J|1i2T1W!sZ$Ti2U1!y~%U!y~21!y~/!#L'-1!t&01000i2V1o!t%$V!#cG%I!#_z%f3Q3Pf6!#`V$O2O6Q2uQ32Q33!z'$!$$s$EQ2rg014OS4MQ!#zP,!$=I$!#zY+!yo%!s3&!#:k%!#r2%f!$=K'!#@|%EO2S4!$9r,FO2S4O!#>M/G!#A#4!$9r0H!#A#4!$9r6H!#A#4!$9r$=Q!$=y$C!#eO%4S!u&,KO!s,'O3f2Q3<Q3G!#@R&A!#@R+TQ1^Q2O!#@@&UQ1!#X1?!#?~F5!#RNA!tI$=S4V!w&+f0!v}%1!s>$W!#jS$PO1O1S4X!#4d`g0164S4YQ2qO1g016TS4Z!xR'4NQ4PQ4QQ!vn+4S!w@'!vY%2!vY+4TQ4U!#rX&!tn&f>O!#r]b2O6!z65;!z3,!#cL%!ty=!xX0!t}3!x;b3!x;M[!u/%!x8$2!x8'\Q!x,c!$YI+H!uU$7O6O7O6i2W2Hh!so$!#3m$!$+@+f<!#uo&DQ!$+24!$'{$!#Eu$]!#NW94]!#=#%]fF!#CN%1OQ4]Q!$'_2!sa-!#]x%F!$Il$!$%s%!tK6!#o>&4^!tK;^!tK&^!#3E$!#m~$4^!#m~3D!~`0!#q1%!tB5!$-s'J!$-s&J!#5P$!s,,O4f3O3S4_!ta;_!ta&_!$+L'!t;&!#n{&4_!#n{/O!#Y0/<!$JJ$!$8e%K!v9<!#\t&4`!tV;`!tV&`!#\f%E!tJ$`!#j|/O2Q2oQ1DQ3>!#yo%!#[d%!v9>M!#3p$aQ1A!#\[$5!s,-O4f6O3S4b!td;b!td&b!#ln'M!u{+F!tp$b!#\D21!#uU0!$1r&6O2Q2v!u&0S4c!#;7%!#^D,A!#^D'4dO2Q4d!#ufH!#pI&N!tm+G!#uq'N!tl,!#3w%!$1L$4cQ1}Q30Q!$-o,7O2S4eQ2vf7!su+S4f!$-o+4e!$-o-4f!s4%35Q!$+o&8!#<2%LO2S4g!#<2+MO2Q3A!#;x0h!#;x/O!#;x4i!#;x/!#nB/!sF$j!u}$WQ1F!$NE$Q!t~%kQ2Vf5!tG&<O2S4lQ1Ff!y#$!#]#$4m!#;v&H!#;v+n!#UJ2S!wm%o!#<0&p!$+L'@!$+Lm3EQ3Ff0f8Q!#qQ%4gQ4hQ4iQ!uV+4k!#p,%!#`S%S4qf5Q4lQ4mQ4nQ4pQ3JQ!$#x$!#Eh$@!$#x~Q1}Q4cO3Q!$#sEO!{A/!#d`%S4rO2Q4r!#b514s!}=;s!}=&sQ1?fM!s}&O2S4tO!#em'4s!#e_,O!$#s>N!ta/!#fj&4uO2Q1?Q4u!{^+!$#sK!tU-!}$%!tT34!v<,4u!u[;u!u[&u!$X%$!}w$!sU$!}x-!#jc8!yJ$r!u6&r!v=+!#f744v!tK;v!tK&v!uC/Q4v!uD2f!#G_&4!$CC&!#~]BQ!#~]1Q!th:w!th;w!th&wQ1?fO!~C-x!t_$J!tv$wQ1>!s>%!w<0!#~X7PO!#Lj&yQ!#{p5S4z!tY;z!tY&zQ1?fN!sr&!#6m%I!tV$zQ1>!s;&1!#~L'!t?'!#ll0!#}l0!#ll$4y!#l`0!#~L2R!s^4!#lA%!}/-!#{x,!#l,8!uT$!#k:0!#~I+QO2S4{!#7\+RO2Q4o!#7\0|!#7\/T!#7\4}!#7\0b!#7\2~!vw'<f?O2S50Q1F!${]$!#ju$5!#N]'!u@'W!u@&!#~:,AO2S52!#g<%5!#g<%53!#7}&M!#7}'54!#7}2XO2S55!#FI%6S56Q3eQ!#zI&\O1f8fG!#zIv!#Tm$4{Q4|Q4}Q!u~%50Q51Q3gf:Q52Q53Q54Q56Q!#x{~!#x{9A!#tZ'57!#Se$!#xv<!#3u$;Q4r!#uq-4r!#36/!s]55!#e%%57!$Ap$!|E%57!|E-!#3M;!tu,!#uW%S58O2Q1?Q58Q!#3`<59!~,:59!tZ&9Q!#3R-59!#3R1!#xv:A!#vd'5:!sp&!$-^%fLQ!#xv+A!#tx&Q1>!xp%!#xv'T!ss/!#vx&5;!#30-TO1Q!s8$1FQ5;!~3,!v4%!sD'!#3<'U!sx/!#u9%!#3J1V!sI/!#u'&5!#3[%5<!}<+!#xv>A!#a5'5=Q!#a5&!wA6>!wA;>!vO&>!#t='!si$S5?!v^$Q!wO$>Q1>!s>%O!#9s';!~l&!tX,!#ua&5@O2Q3sQ!t`/!#xE'!s;,3S5AQ3vQ5A!sH1!sv+YO1fBO3Q!#3Z%3S5B!sV$BO!#xg7A!#s{&S5CQ!#s~'5D!up;!#g7%5DQ1?fXQ!#mj/S!um$DQ1>!s;&!z>+!u;%!t/+3S5E!#xg6Af[O1fDO3S5!yw$[!t[%G!t[$S5H!t^6G!t^&G!#oJ'[!t^'S5IfT!ta$GQ1>!s>&1S5JO2S5K!#9#%XO2S5L!#9#+!%,Q&!#6j&ZO!#^f25M!#96/[!#9635N!#96/!#vs%!#96+5OQ1DQ4OQ1F!$Y]$]!u]%P!v-6^O1fG!x<%^!sL%!$?~$fAQ38Q1F!$Eq$`!sA%R!#93&T!#93+S!#932_!uG&!sD$TQ4>Q!#u0&c!zU/cO1fLO3S5U!#u0v5EO1Q4BQ5HQ5KQ2oQ5IQ5JQ5LQ5MQ5NQ!vA+5P!x_3!$1W%5QQ1?f\!v7+!z$$!v3$5RQ5SQ5TQ4CQ!#n<25UO2fa!uc'!uR%!#n<q[O!#n<-5VQ11fUQ!#n</Af\O1fEO3S5WQ!#=I$!#n<755!sc/5Wf0O2Q!#n,85F!sI$5!tI/XO2!sf$!#n,6!tt$!t&&5W!#n,9!sK1f!#n,05VfLO6Q55fN!#n,'5FQ55O2Q!tI$4JfXQ5FfM!#n$&[O1!sR%!t$$fL!#n$$!sw$O!#j}'!#mo3!w%$R!sL$!#md'5@Q!#B3'!#md-!#mT'!#7--!#mT$!#7-'Q!#mIU!sU$T!s+$!#m?]!#P`%N!#MC%f8Q4uf:f7f!z{$!#m4$4eQ4f!#m4/4bQ4MQ!#[G2!#Z#'!xq'!s3&!#EP'!t6$!#m/,!$oG1!#5C$8O2S5YQ!$\#$!#QK&5Z!sj,PO!s,'O3f3Q1WQ4q!$o_%4VQ!#j+$!$3G$1S5[!|Tb4YQ4aO1Q4Z!uE'!u'25YQ5Z!xP&!#K:&!td21!$FCV!$Dz,!%50>!uC$=!t1$[!%4}1!u~+f@O!#k<m!xC,;!x@,2!x@9!v;,!w}0!v?34[Q4\Q!wrd!%DZ'M!t2$=!#iq$O4i2X2Pq!sq$Xi2Y2R!s2%Y!|D?2126i2Z2H!sR%Z!s+$3O4i2[3SHM!sG$[Q13Q2>Q!%7f&E!~%$1?fC!s4+f>O4eQ1LfEO1g0172!s=$!tb$\3Hws!sn$\i2]3Hpb!t2$]i2^3Hh!s3%^i2_3Hhs!s3$_i2`2L!#l3$`i2a2Lp!s2$ai2b3Ew!$s~$bi2c2Hk!s2$ci2d3Ew!sd%di2e2H!wn%ei2f2H!#65$f!u|'11!#3B8!s+$0!sL%i2g1x!vO112g!sQ+i2h1!tI%hi2i2BP!s2$ii2j2B!${9$j!s+$Po").
Qed.

Lemma lmb_cont : forall s cur ch bl nice limit se1 se s' b' se1' se' cur' ch',
  longest_match_body s cur ch bl nice limit se1 se = (s', b', se1', se', cur', ch', true) ->
  cur' = arr_get (ds_prev s) (Z.land cur (ds_w_mask s)) /\ limit < cur' /\ (s' = s \/ s' = set_match_start s cur).
Proof.
  intros s cur ch bl nice limit se1 se s' b' se1' se' cur' ch' E.
  unfold longest_match_body in E. cbv zeta in E.
  destruct (_ || _ || _ || _).
  - destruct (Z.ltb_spec limit (arr_get (ds_prev s) (Z.land cur (ds_w_mask s)))) as [L|L].
    + destruct (negb _); injection E as <- <- <- <- <- <- ; [split; [reflexivity | split; [exact L | left; reflexivity]]|].
      all: try discriminate.
    + injection E as <- <- <- <- <- <- . all: discriminate.
  - destruct (bl <? _).
    + destruct (nice <=? _).
      * injection E as <- <- <- <- <- <- . all: discriminate.
      * change (ds_prev (set_match_start s cur)) with (ds_prev s) in E. change (ds_w_mask (set_match_start s cur)) with (ds_w_mask s) in E.
        destruct (Z.ltb_spec limit (arr_get (ds_prev s) (Z.land cur (ds_w_mask s)))) as [L|L].
        -- destruct (negb _); injection E as <- <- <- <- <- <- ; [split; [reflexivity | split; [exact L | right; reflexivity]]|].
           all: try discriminate.
        -- injection E as <- <- <- <- <- <- . all: discriminate.
    + destruct (Z.ltb_spec limit (arr_get (ds_prev s) (Z.land cur (ds_w_mask s)))) as [L|L].
      * destruct (negb _); injection E as <- <- <- <- <- <- ; [split; [reflexivity | split; [exact L | left; reflexivity]]|].
        all: try discriminate.
      * injection E as <- <- <- <- <- <- . all: discriminate.
Qed.

Lemma lm_curs_bound : forall f s cur ch bl nice limit se1 se BP WS,
  (forall q, WS q -> 0 <= q < ds_w_size s /\ (arr_get (ds_prev s) q = 0 \/ (1 <= arr_get (ds_prev s) q <= BP /\ WS (Z.land (arr_get (ds_prev s) q) (ds_w_mask s))))) ->
  0 <= limit ->
  1 <= cur -> WS (Z.land cur (ds_w_mask s)) ->
  Forall (fun c => 1 <= c <= Z.max cur BP) (lm_curs f s cur ch bl nice limit se1 se).
Proof.
  induction f as [|f IH]; intros s cur ch bl nice limit se1 se BP WS H2 Hlim Hc1 Hcw.
  - cbn [lm_curs]. constructor; [lia | constructor].
  - cbn [lm_curs].
    constructor; [lia|].
    destruct (longest_match_body s cur ch bl nice limit se1 se) as [[[[[[s' b'] se1'] se'] cur'] ch'] cont] eqn:E.
    destruct cont; [|constructor].
    destruct (lmb_cont _ _ _ _ _ _ _ _ _ _ _ _ _ _ E) as (Ecur' & Hlt & Es').
    destruct (H2 _ Hcw) as [_ [Z0|[B W]]]; [rewrite <- Ecur' in Z0; lia|]. rewrite <- Ecur' in B, W.
    assert (Es : ds_prev s' = ds_prev s /\ ds_w_mask s' = ds_w_mask s /\ ds_w_size s' = ds_w_size s)
      by (destruct Es' as [-> | ->]; repeat split; reflexivity).
    destruct Es as (Ep' & Em' & Ew').
    eapply Forall_impl; [| apply (IH s' cur' ch' b' nice limit se1' se' BP WS); [rewrite Ep', Em', Ew'; exact H2 | exact Hlim | lia | rewrite Em'; exact W]].
    intros c Hc. cbv beta in Hc. lia.
Qed.

Lemma lm_visited_bound : forall s1 str k,
  CHAIN s1 (str - 1) (str - 1) ->
  ds_w_size s1 = 2 ^ k -> 0 <= k -> ds_w_mask s1 = ds_w_size s1 - 1 -> arr_len (ds_prev s1) = ds_w_size s1 ->
  arr_len (ds_head s1) = ds_hash_size s1 -> 0 <= ds_hash_mask s1 -> ds_hash_mask s1 = ds_hash_size s1 - 1 ->
  0 <= str < 2 ^ 16 -> MIN_LOOKAHEAD <= ds_w_size s1 ->
  let s2 := fst (insert_string s1 str) in
  let cur := snd (insert_string s1 str) in
  cur <> 0 -> ds_strstart s2 = str ->
  Forall (fun c => 0 <= c < ds_strstart s2) (lm_visited s2 cur).
Proof.
  intros s1 str k HC Ews Hk Ewm Lp Lh Hm0 Ehm Hstr Hmla s2 cur Hnz Estr.
  destruct (CHAIN_insert_string s1 str (str - 1) (str - 1) k HC Ews Hk Ewm Lp Lh Hm0 Ehm Hstr) as [(WS & H1 & H2) Hcur].
  fold s2 in H1, H2. fold cur in Hcur.
  destruct Hcur as [Z0|B]; [exfalso; exact (Hnz Z0)|].

  unfold lm_visited. cbv zeta. rewrite Estr.
  assert (Hcw : WS (Z.land cur (ds_w_mask s2))).
  {
    assert (Hslot : WS (Z.land str (ds_w_mask s1))).
    {
      subst s2 cur. rewrite insert_string_eq in H1. cbv zeta in H1. cbn [fst snd] in H1.
      set (h := update_hash s1 (ds_ins_h s1) (arr_get (ds_window s1) (str + (MIN_MATCH - 1)))) in *.
      pose proof (update_hash_range s1 (ds_ins_h s1) (arr_get (ds_window s1) (str + (MIN_MATCH - 1))) Hm0) as Hh. fold h in Hh. rewrite Ehm in Hh.
      specialize (H1 h).
      change (ds_hash_size (set_head ?x ?a)) with (ds_hash_size s1) in H1.
      change (ds_head (set_head ?x ?a)) with a in H1.
      change (ds_w_mask (set_head ?x ?a)) with (ds_w_mask s1) in H1.
      specialize (H1 ltac:(lia)). rewrite arr_get_set_same in H1 by (rewrite Lh; lia).
      assert (Ew16 : wrap16 str = str) by (rewrite wrap16_mod; apply Z.mod_small; lia). rewrite Ew16 in H1.
      destruct H1 as [S0|[_ W]]; [|exact W].

      exfalso. lia. }
    pose proof (H2 _ Hslot) as [_ P].
    subst s2 cur. rewrite insert_string_eq in P |- *. cbv zeta in P. cbn [fst snd] in P |- *.
    change (ds_prev (set_head (set_prev ?x ?b) ?a)) with b in P.
    change (ds_w_mask (set_head (set_prev (set_ins_h s1 ?hh) ?b) ?a)) with (ds_w_mask s1) in P |- *.
    rewrite arr_get_set_same in P by (rewrite Lp; pose proof (land_wmask_range k str Hk); rewrite <- Ews, <- Ewm in *; lia).
    destruct P as [Z0|[_ W]]; [exfalso; rewrite insert_string_eq in B; cbv zeta in B; cbn [snd] in B; lia | exact W]. }
  match goal with |- Forall _ (lm_curs ?f _ _ ?ch ?bl ?nice ?limit ?se1 ?se) =>
    pose proof (lm_curs_bound f s2 cur ch bl nice limit se1 se (Z.max (str - 1) (str - 1)) WS H2) as HB end.
  eapply Forall_impl; [| apply HB; [| lia | exact Hcw]].
  - intros c Hc. cbv beta in Hc. lia.
  - assert (Ews2 : ds_w_size s2 = ds_w_size s1) by (subst s2; rewrite insert_string_eq; reflexivity).
    rewrite Ews2. unfold NIL, MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *. destruct (Z.ltb_spec (ds_w_size s1 - (258 + 3 + 1)) str); lia.
Qed.
