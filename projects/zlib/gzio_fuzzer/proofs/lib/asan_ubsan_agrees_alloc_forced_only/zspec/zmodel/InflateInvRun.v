(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/InflateInvRun.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 332 lines of code are new or changed and 7 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/zspec/zmodel/InflateInvRun.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import ZChecksum.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import InflateInv.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel Require InflAdlerExact.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_InflateInvRun () := KReplay.lz_vm "##oBI:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only5zspec6zmodel<InflateState=i!s3%_state00!tD~!tD-5icall!t<~!t<2regs00C!t<{:!t<&Inv4RINVC56Stdlib6ZArith6BinInt1Z2lt!sB<3addC!v-~!v-,7ir_bitsK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI3I!sK+4Init5Logic2eq00I!tP?!wv}6ZIface7arr_len!w<~!w<-8ic_input!v,83and00!yO>e!wt@1!vJ~!vJ,ge!z}=8eqb_spec!{&~!{&2have!vk29Datatypes7reflect!vs>3eqb!sf<4boo!#4P~!#4P/4ares!{u/!t[3unit00K!t[~!t[32!t;~!t;-2iw01!uN~!uN41K!w'A1!z~~!z~-6wset_rK!#;G~!#;G21!}Q~!}Q2next!#4A~face6wrap32!~==sub!x;~!x;/ir_put!v}~!v}2lef!v}~!v}-64!#7u~!#7u1old!uK~!uK$5shl!uJ~!uJ05ir_in!z@~!z@2o!z@~!z@06ir_re!#@V82ex!#;{~!#;{-2iw!#DR}=!t9&InvRun5same5!t;~!t;0tcons!#5-<mul!sC=pow!w_85False00K!#ET;1K!#Hv:1C!s[8no!#D=<>pow_pos_nonneg!ta84True!#B~=:pow!sf&!#=K<list02I4!sj&9micromega:ZM!s1';!t#%!wx$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@!wV7!sD,!t$75Tauto8GFormula08I!voC7!sQ'0C!su;5eKind!t<<4ki!{]%!t\D7!sJF4K!u$L!tA77EnvRing5PExpr!#S`H1!tAD3Op2!t=G!yC=6option!{q8!sk23!t]I3!vkF5!sqI5!xi<8B!sq&!sH6!|@-CZ!sT$Checker_soundK!#Oy@1!sxA=!sx0!sR6!{n&4find!#9G~!#9G,8pull_acc!#809x!#8098eq_ind_r!xjE!{dE!#5W%4!sr>3Pol!zI/!#X75!#3~@!~&G3!uCE5!#E]~face9!#L%$_id!t[E7!v->N02!#Cy~!#Cy+3w_r!t8~!t81!#\1|;!t8&Arms8PULLBYTE!uN~!uN-:irset_bits!t?~!t?5hold!#B@;6shiftr!#45~!#45-drop_acc".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Definition same5 (r r' : iregs) : Prop :=
  ir_put r' = ir_put r /\ ir_left r' = ir_left r /\ ir_in r' = ir_in r /\ ir_out r' = ir_out r /\ ir_ret r' = ir_ret r.

Lemma same5_refl : forall r, same5 r r.
Proof. intros r. repeat split; reflexivity. Qed.
Lemma same5_trans : forall r1 r2 r3, same5 r1 r2 -> same5 r2 r3 -> same5 r1 r3.
Proof. intros r1 r2 r3 (A1&A2&A3&A4&A5) (B1&B2&B3&B4&B5). unfold same5. rewrite B1, B2, B3, B4, B5. auto. Qed.


Definition tcons (r r' : iregs) : Prop := ir_bits r' + 8 * ir_have r' = ir_bits r + 8 * ir_have r.
Lemma tcons_refl : forall r, tcons r r.
Proof. intros r. unfold tcons. reflexivity. Qed.
Lemma tcons_trans : forall r1 r2 r3, tcons r1 r2 -> tcons r2 r3 -> tcons r1 r3.
Proof. intros r1 r2 r3 A B. unfold tcons in *. lia. Qed.


Lemma pow2_le_mono : forall a b, 0 <= a <= b -> 2 ^ a <= 2 ^ b.
Proof. intros a b H. apply Z.pow_le_mono_r; lia. Qed.


Lemma pull_acc : forall hold bits b, 0 <= bits -> bits + 8 <= 64 -> 0 <= hold < 2 ^ bits -> 0 <= b < 256 ->
  wrap64 (hold + shl64 b bits) = hold + b * 2 ^ bits /\ 0 <= hold + b * 2 ^ bits < 2 ^ (bits + 8).
Proof.
  intros hold bits b Hb Hb8 Hh Hbb.
  assert (P : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (E : 2 ^ (bits + 8) = 2 ^ bits * 256) by (rewrite Z.pow_add_r by lia; reflexivity).
  assert (R : 0 <= hold + b * 2 ^ bits < 2 ^ (bits + 8)) by (rewrite E; nia).
  split; [| exact R].
  unfold shl64. rewrite Z.shiftl_mul_pow2 by lia.
  assert (B64 : 2 ^ (bits + 8) <= 2 ^ 64) by (apply pow2_le_mono; lia).
  rewrite (wrap64_id (b * 2 ^ bits)) by nia. apply wrap64_id. lia.
Qed.


Lemma drop_acc : forall hold bits n, 0 <= n <= bits -> bits < 64 -> 0 <= hold < 2 ^ bits ->
  wrap32 (bits - n) = bits - n /\ 0 <= Z.shiftr hold n < 2 ^ (bits - n).
Proof.
  intros hold bits n Hn Hb Hh. split; [apply wrap32_id; lia|].
  rewrite Z.shiftr_div_pow2 by lia.
  assert (P : 0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia).
  split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; [lia|]. rewrite <- Z.pow_add_r by lia. replace (n + (bits - n)) with bits by lia. lia.
Qed.


Lemma land7_le : forall b, 0 <= b -> 0 <= Z.land b 7 <= b /\ Z.land b 7 < 8.
Proof.
  intros b Hb. change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound b 8 ltac:(lia)). pose proof (Z.mod_le b 8 ltac:(lia) ltac:(lia)). cbn. lia.
Qed.


Lemma BITSv_le : forall hold n, 0 <= n -> BITSv hold n <= Z.shiftl 1 n - 1.
Proof. intros hold n Hn. rewrite Z.shiftl_1_l. pose proof (BITSv_bound hold n Hn). lia. Qed.


Lemma mod_pow2_le : forall a b B, 0 <= b <= B -> (a mod 2 ^ B) mod 2 ^ b = a mod 2 ^ b.
Proof.
  intros a b B H.
  assert (P : 0 < 2 ^ b) by (apply Z.pow_pos_nonneg; lia).
  assert (PB : 0 < 2 ^ B) by (apply Z.pow_pos_nonneg; lia).
  assert (E : 2 ^ B = 2 ^ (B - b) * 2 ^ b) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  rewrite (Z.mod_eq a (2 ^ B)) by lia. rewrite E at 1.
  replace (a - 2 ^ (B - b) * 2 ^ b * (a / 2 ^ B)) with (a + (- (2 ^ (B - b) * (a / 2 ^ B))) * 2 ^ b) by lia.
  apply Z.mod_add. lia.
Qed.

Lemma pull_prefix : forall hold bits b, 0 <= bits -> 0 <= hold < 2 ^ bits -> (hold + b * 2 ^ bits) mod 2 ^ bits = hold.
Proof.
  intros hold bits b Hb Hh. rewrite Z.mod_add by (pose proof (Z.pow_pos_nonneg 2 bits); lia). apply Z.mod_small. exact Hh.
Qed.

Definition htrunc (h b : Z) : Z := h mod 2 ^ b.
Definition hpre (h' b h : Z) : Prop := htrunc h' b = h.
Lemma hpre_same : forall h b, 0 <= h < 2 ^ b -> hpre h b h.
Proof. intros h b H. unfold hpre, htrunc. apply Z.mod_small. exact H. Qed.
Lemma hpre_down : forall h2 h1 h b b1, 0 <= b <= b1 -> hpre h2 b1 h1 -> hpre h1 b h -> hpre h2 b h.
Proof. intros h2 h1 h b b1 Hb A B. unfold hpre, htrunc in *. rewrite <- (mod_pow2_le h2 b b1) by lia. rewrite A. exact B. Qed.

Section R.
  Variables (NI NO : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Local Notation RINV := (RINV NI NO).

  Lemma PULLBYTE_run : forall s c r, RINV r -> ir_bits r + 8 < 64 ->
    arr_len (ic_input c) = NI -> (forall i, 0 <= i < NI -> 0 <= arr_get (ic_input c) i < 256) ->
    match PULLBYTE (mkW s c r) with
    | ARun _ w' => exists r', w' = mkW s c r' /\ RINV r' /\ same5 r r' /\ tcons r r'
                   /\ ir_bits r' = ir_bits r + 8 /\ ir_have r' = ir_have r - 1 /\ ir_next r' = ir_next r + 1 /\ 0 < ir_have r
                   /\ ir_hold r' = ir_hold r + arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r
    | ALeave w' => w' = mkW s c r /\ ir_have r = 0
    | ARet _ _ => False
    end.
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflateInvRun ()) [] "#'r<p%1p%2p%3p%4p%5p%6p'2g0000g001fg003TS10g005BS11p,2NIp,2NOf0O3S12g006kS13g007GS14g007dS15f1O1g009RS16g00:0S17Q!s%$g00:US18O1O1S19O1S1:O1S1;O2Q16Q!sM'Q1:!sH%<O1S1=O1S1>O2g00;:S1?g00;TS1@g00<2Q!s-$=ZS1Af3O1O2!tt$O3!s>%?IS1Bg00?dS1Cg00@@S1Df0O2S1EQ13f0!sT%2O2Q1BQ1CQ1Dg00@^S1FQ1@Q1Af6O1f1O3S1GO2Q13Q1G!tw-=O1!tv%HO2O2pB1000i201ipB1120g00BFg00BhS1If4O1Q1D!u=$DVS1JQ1?!t2$!s@+3g00E9S1K!s:-!th$!s7$5!se,EVS1LQ!sh/6!sh,F6S1Mg00GcS1Np-0Q1LQ1MQ1NO1f1g00HCS1OQ1Ng00J0S1Pf:f9f8O3S1Q!t'$K[S1R!sF%MHS1Sg00MhS1TQ1Qg00OUS1UQ!xY$QCS1Vf8O1!v/$8O1!se$S1S1Wg00TXS1XQ1I!sG1!y-$U5S1Yf8!s2$VbS1Z!s2&XPS1[!t&%Z7S1\!s=&[eS1]Q!wW+9O1Q!tF%O3Q15!s/$2O2O1Q1WQ14!s9&Q1;!t<&]KS1^!sq&_7S1_!s2&`dS1`!sd$9O2O3n010!s#$20001g00bQS1aQ10!s%$BQ!z5$bkS1bf1Q1Pf=f<f0O3O3!sC$2Q!y}$dVS1cf;f0O!s7&fCS1d!s7+!wv'5f0O1!tz&;!tz'3!sG-I!sG%!v^$;!v^0!sL/V!sm+V!sL83Q1D!sh&O2!s['\!s[+\f;!v#$h0S1e!v~,<!v~%;O1!ye$hMS1f!{Y'!}n&g!u/&O2S1h!wC$3!s+$!s$-i212r'pB0121!ur,bf0Q1Pf;f:f9!vZ%!uf'9!{#&!yZ$hjS1ii221xi231ai242w'i252rci261wn1011220003211231241012420125126f1!t#,7!t#&S1jg00iGS1k!tY%Q1QQ1Q!tR/8!|S,ibS1l!sK%O2f0O4i271E!uE$7f0!vU$j<Q1jO1!#3>'!zS'!#3P+!sz&!xi04!sM&!sB+!#4]'!s[+Y!sm4Z!sm7!sM$!sB+p,2NO!y40!{Z$!t+/!su%!sV$Q!{l%O2!s9$_!sP'O!#5_-X!s?&!tM-!th/!tk+!}8&!z,$!}1&>!#6O/Q!~$%!sI&!s2$Q1fQ!y\%!}t'!s$6Q!}51!wT$TQ1Pf<f;f:O3Q1U!vn&:!{c/S1m!~h$!|K$!s@2nO1Q1Y!s<%Z!s,%[!{r&!s3$!#3m,!|_$!t%$O3S1oQ15!s2$2!#3p0!s\$;O2S1pO1Q1^!s7%_!s,%`!sX$9O2!u''!#360Q1cf:!~x+d!s2-!#3+/p!~x7n!~g7m!~V2!t~$!~V7!tl$eQ1o!wN,!uR'!~%6!}{'f7!{O,:!z`2!#3k'!{O1!vc$!sB&!{O7;!sm2Z!sm7!sM$!sB+!{O7;!{O9!s]$_!sy'C!s2&!{O9!t1/!th1!{O-;!{++!#7^%!{O5!sI,!s2$Q!#5v%!s$4!vZ0<!vZ7<!vZ%<!vZ;<!vZ4!sm6!sM$!sB+!vZ7<!vZ9!s]$_!sy'C!s2&!vZ9!t1/!th1!vZ-<!vZ-<!vZ9!sI,!s2$!z[,!s?$!vd9!#3%9@f?f>!#3%->O!~g0q!#3%+!s@2rO1Q1Y!s<%Z!s,%!#3%&!s3$!#3%,?O1!t%&O3S1sQ15!s2$2!#3%0!s\$;O2S1tO1Q1^!s7%_!s,%`!sX$!#3%%@f?!#3%5>!#3%,>!#3%8t!#3%6r!#3%6q!#3%1!t~$!#3%6!tl$eQ1s!wL,!uR'!#3%>0!{;,>!{;7!vQ$If?!{;;?!{;4?!{;7!sm$Z!sm,!{;3?!{;9!s]$_!sy'C!s2&!{;9!t1/!th1!{;-?!{;-!sW$!{;5!sI,!s2$!vm,?!{;=!vR1@!vR%@!vR;@!vR4@!vR7!sm$Z!sm,!vR3@!vR9!s]$_!sy'C!s2&!vR9!t1/!th1!vR-@!vR-@!vR9!sI,!s2$!vR,@!vR9!~e<DfCfB!~e/BO!~K0u!~e,!s@2vO!~e$!s<$Z!s,%!~e'!s3$!~e-CO1!t%&O3S1wQ15!s2$2!~e1!s\$!~e$xO!~e$!s7$_!s,%`!sX$!~e&DfC!~e6B!~e-B!~e9x!~e7v!~e7u!~e2!t~$!~e7!tl$eQ1w!wJ,!uR'!~eB!{#-!sk$!t3&!{#7C!{#4C!{#7!w-$!sB&!{#7C!{#9!s]$_!sy'C!s2&!{#9!t1/!th1!{#-C!{#-!sW$!{#5!sI,!s2$!v[,C!{#;!v,-D!v,4D!v,7D!tz%D!v,;D!v,9!s]$_!sy'C!s2&!v,9!t1/!th1!v,-D!v,-D!v,9!sI,!s2$!v,,D!v,7!~+<HfGfF!~+/FO!}j0y!~+,!s@2zO!~+$!s<$Z!s,%!~+'!s3$!~+-GO1!t%&O3S1{Q15!s2$2!~+1!s\$!~+$|O!~+$!s7$_!s,%`!sX$!~+&HfG!~+6F!~+-F!~+9|!~+7z!~+7y!~+2!t~$!~+7!tl$eQ1{!wH,!uR'!#=kGY!t%'!zZ-G!zZ7!vc$!sB&!zZ7G!zZ9!s]$_!sy'C!s2&!zZ9!t1/!tA&!zZ5G!zZ-!sW$!zZ5!sI,!s2$!v8,G!zZ9!uq-H!uq7H!tf%H!uq;H!uq9!s]$_!sy'C!s2&!uq9!t1/!tA&!uq5H!uq-H!uq9!sI,!s2$!uq,H!uq5!}K<LfKfJ!}K/JO!}10}!}K,!s@2~O!}K$!s<$Z!s,%!}K'!s3$!}K-KO1!t%&O3S20Q15!s2$2!}K1!s\$;O2S21O!}K$!s7$_!s,%`!sX$!}K&LfK!}K6J!}K-J!}K821!}K7~!}K7}!}K2!t~$!}K7!tl$eQ20!wF,!uR'!}KHZ!t%'!zF1!vQ$ZfK!zF;K!zF9!s]$_!s]%!zF&K!zF;!t1/!tA&!zF5K!zF-!sW$!zF5!sI,!s2$!u~,K!zF7!u]1L!tR%L!u];L!u]9!s]$_!s]%!u]&L!u];!t1/!tA&!u]5L!u]-L!u]9!sI,!s2$!u],L!u]3!|{<PfOfN!|{/NO!|a/22!|{,!s@23O!|{$!s<$Z!s,%!|{'!s3$!|{-OO1!t%&O3S2!|h$NO!|{4!s\$!|{$5O!|{$!s7$_!s,%`!sX$!|{&PfO!|{6N!|{-N!|{95!|{623!|{62!#ih2!t~$!|{7!tl$eQ24!wD,!uR'!#FNJ!vc/!z29O!z29!vv$_fO!z2-O!z2;!sR$Z!sR'Y!s/'!z21O!z2-!sW$!z25!sI,!s2$!ul,O!z25!u8-P!u89P!u8%P!u8-P!u8;!sR$Z!sR'Y!s/'!u81P!u8-P!u89!sI,!s2$!u8,P!u81!|B<TfSfR!|B/RO!|$06!|B,!s@27O!|B$!s<$Z!s,%!|B'!s3$!|B-SO1!t%&O3S28Q15!s2$2!|B1!s\$!|B$9O!|B$!s7$_!s,%`!sX$!|B&TfS!|B6R!|B-R!|B99!|B77!|B76!|B2!t~$!|B7!tl$eQ28!wB,!uR'!|BH!u]$!ye7!vS$_fS!ye-S!ye;!sR$Z!sR'Y!s/'!ye1S!ye-!sW$!ye5!sI,!s2$!uI,S!ye3!tw-T!tw%T!tw-T!tw;!sR$Z!sR'Y!s/'!tw1T!tw-T!tw9!sI,!s2$!tw,T!tw/!{\<XfWfV!{\/VO!{B0:!{\,!s@2;O!{\$!s<$Z!s,%!{\'!s3$!{\-WO1!t%&O3S2<Q15!s2$!{\2!s\$!{\$=O!{\$!s7$_!s,%`!sX$!{\&XfW!{\6V!{\-V!{\9=!{\7;!{\7:!{\2!t~$!{\7!tl$eQ2<!w@,!uR'!{\B!yL'!u],!yL+V!yL;!vh$ZfW!yL'W!yL7W!yL-!sW$!yL5!sI,!s2$!u2,W!yL1!tI-X!tI%X!tI'X!tI7X!tI-X!tI9!sI,!s2$!tI,X!tI,!zm<\f[fZ!zm/ZO!zS0>!zm,!s@2?O!zm$!s<$Z!s,%!zm'!s3$!zm-[O1!t%&O3S2!yT$Z!zm5!s\$!zm$AO!zm$!s7$_!s,%`!sX$!zm&\f[!zm6Z!zm-Z!zm9A!zm7?!zm7>!zm2Z!zm;!tl$eQ2@!w>,ZO!#JdJX!uV+Z!t0'Y!s/'!xv1[!xv-!vm$!xv5!sI,!s2$!t^,[!xv/!s}1\!s}-\!s}9!sI,!s2$!s},\!s}'!ys<`f_f^!ys/^O!yY0B!ys,!s@2CO!ys$!s<$Z!s,%!ys'!s3$!ys-_O1!t%&O3S2!uL$^!ys5!s\$!ys$EO!ys$!s7$_!s,%`!sX$!ys&`f_!ys6^!ys-^!ys9E!ys7C!ys7B!ys2^!ys;!tl$eQ2D!w<,^O!#5bM!v+,!xR&^!xR9_!xR-_!xR/_!t<'f\Q1Vf`!$0O$US2F!sG$6Q1<O1S2GO2S2H!uG'gO2S2I!t+&2!$<m&!u:'!sS%J!$<d&!s+%S2K!t\'!sd$Lg00k=S2Mg00kYS2N!s`%f1O3pB0000i282Ha!uh$8S2OQ2LQ2M!tA'!t'/!sF$PQ!u#&5fb!ua$!tm+15fc!us+!w,-d!zF%Q!tu1!t5&!t]%15fe!$?J$!ta%!t[%!tX0!su+e!su%R!tg1!wJ0d!wJ-dO1Q2Q!wk0V!sj%!sG$!s2$!#C_$2O2f4!sk,f!sk-g!x7/g!tO%S!sz05fh!y2-h!y2&!tC0i!tC-i!tC/9!sk,j!t&%T!sn&k!sn&p,4NO3!su,!#<o%S2UQ13!s3$!wp$S2VO2S2WQ1BQ2UQ2V!tN0n!tN-n!tN/0!sS%p,4NI!t32IO2S2X!t3&I!t3&YO2S2Z!t3$XQ2Y!t30s!t3-s!t32!sS$2IfDf0f<!|r&3!yV$!yG1w!u{%[!xP$123!~&$@!$FK$l=S2\g00l]S2]g00mIS2^g00n5S2_!sI%n^S2`!s1%oGS2aQ!s%'g00ofS2bO1O1S2cO1S2dO1S2eO2Q!sc$Q!s^$Q2dO2S2f!s4'bO2S2gO3O3g010ES2hO2g0111S2iQ2]!$>b$11QS2j!s5$g0121S2k!tQ$12OS2lQ1@f2O2S2mf1Q!s5%3O2S2nO4S2og012mS2pQ1@!sd$3KS2qg013oS2r!s;'4ZS2sQ1NQ1Ng0159S2tg015YS2uQ!sL&Q!sG'Q!sB$6=S2v!sB;aS2w!to%7LS2x!s1&oS2y!#9/'zg018TS2{g019;S2|!wK$DO2S2}O4Q1SO7O6g019^S2~Q1NO1Q2q!t>7Q!tU9Q!tP':@S30!w1$x!t1$8O2S31Q2zO3Q2{!s<'!$BY%2S32!tL&Q!tE^Q2}g01:cS33Q2z!swiQ33Q31!sr&S34!su'g01;JS35!sc834!s}A3!se$nS36Q!uo+O7O8!s$%g01<U!sd,tO2S37g01=7f0f2Q1lQ1Lg01=iS38!#;^%Lg01>If0f2O2Q38O3dg01?5!xK%f1O3O4S39i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!~2$<i2=4__x!~@%=i2>4__x3!s4$>!~'+!#=;$f2Q1DO3Q1i!#:\%3:!#=T&4f1f3O2f2O3!#3f$f4O2S3;!s3&3!#6]$3;Q13f4f5O2!#9W0!s+212<!s+$=!s+$>f0Q1Ifx!#4P%Q1VfxO1fpfefifmO7i2?7__arith!uW$?i2@7__sat34!s7$@i2A2H6!uJ$Ai2B2H5!s2$Bf1f0O2n20!$Mb&12!s/&!s^$3i2C2H4!sR$Ci2D2H!v6%D!s^EE2H!vp%Ei2F2H!w2%F!s^=i2G2H!#<9$Gi2H1H!s1$H!sW?I!uZ&3!tB$I!u`'J!s=&5!s7$Ji2K!s7&6!s7$K!#;//!#D{&a!#D{$`O1O3S3<!#8d$3<Q!$U~$g01?TQ1\!sM%5!s,%!sa'b!sa%a!sa%=Q2HQ2KQ2OQ!#?d-c!~k%>!#?g/!#>8+DQ!#>a/!yq$?!#?[2f!#?[4S3@!#?^8f!t>%A!#AG13B!ur6f!u7%e!u7%CO2S3D!uu$C!uu$S3E!u%,!s~$!#?_+!si'h!si%g!si%FO2S3G!uO$!sG'i!sG%hO1O3!s|&H!#A</i!u#%!#<M$!s5$!uC,!sB$O2S3JQ2T!#?g+\fk!s[%K!s[&l!s[/l!sB%LO2S3M!#A2/m!s@%N!#@E%m!#@E%S3O!sJ,n!u^$>!s7,o!s[%P!s[&p!s[+Q!#@}&!#@X/!s]'s!sn$!#@B1!#?u/!sP'x!t/%R!#?b-H!#?b-S3S!#?e5|!v:%!#?b$S3TQ1@Q!#>$%Q!#=y%!#=Z%!t,$UQ!#=P%!#9+:!#8W+Q34O8Q37Q39!#6V$!#6J$!#6A$!#69$S3V!xN$!y7&!t1%W!#4t-S3Xf0Q15f}O1f=O2!#4N$!}a'L2H8!sp$Li2M2H7!s2$M!#3cB!#4u$!#4oH!#4i$!#4cD012E!#4QB!#4K$!#4FB!#4;-!#40$!#3}$!~v03>Q3?Q3@Q!}G%3DQ!|s&4!|s&!#Qj$3Y!y{$f4Q3GQ!|?%3IQ3J!sQ,j!sQ+Z!sQ%9Q3KQ!{W%3NQ!{9&4!{9&!sQ$!sN%>Q3PQ!z{=4!z{&!sX-!{'B4!{'&!sX1!sE$3SQ!zW9!zME!#?T@0!#?Z$Q!#Ct%!u~$[O3S3\Q36!s<'!}\$]!#@w'^!#An+!t&@\Q33Q!s^+!{pC!t8$3Q14f0!tV&_!tH&`!v<%f!wn'a!#M:$!|2-!|/,{!|/1!|%%!{{~!{{~!{{I!sX$7Q!#Xw+!#[3&aO1Q1]Q3=Q!#<]$O!#Zu%!sC,e!sC$!#5]&!sI'2S3b!#Y[%CQ1DQ3b!#=a%b!sR'4!sU&!wU$O!#^]-!tP1bO!#\]0c!#:`$b!#;%$cQ!#VQ&!tf-b!tf&c!tf,b!tf,d!tf0d!tf&d!tf0b!tf0!#_F;ffefd!#_F-dO!#_+-3e!#_F+!s@2fO1Q1Y!s<%Z!s,%!ug'd!ug2e!ug%d!ug%!#Xk+O2O1S3h!#_I+d!u'&S3iO1Q1^!s7%_!s,%`!s[$!#_I%ffe!#_I5d!#_I,d!#_I73i!#_I53f!#_I53e!#_I1!#BB%!#_I4d!ws&gQ2Q!wg%j!#vZE3hQ3j!x7/!ss%e!ss&CQ2R!ss%k!xN&k!xN0e!xN0g01AD!xP9ifhfg!xP/g!x61l!xP,!s@2mO1S3nQ1Y!s?%Z!s,%!xS'!s3$]Q3FQ!#[b&!#d]0g!x:+oO1S3pQ1^!s:%_!s,%`!s[$!x=&ifh!x=6g!x=-g!x=9o!x=7m!x=7l!x=2!#]e$3q!x@7g!wK&FQ2S!wK%r!x@;!vv,f!v\1s!vv,!s@2tO1S3uQ1Y!s?%Z!s,%!vv'!s3$!|K-!tZ$!t+$O3S3vQ!#Ga&!|K%wQ1WQ3YO1S3xQ1^!sd%_!s,%`!sO$9S3yQ!$o_+!y&$hfgffO3Q3y!wE%hfgQ3yO3S3!$E;&!#P-$!#_I$3!$E;&cff!sY&!wY$!s3-!wZ&Q3yO1Q3Y!w[1!s<&!$]@0V!s<&s!w]2!#K5%{!w]+!sN%!v:-eQ3vQ3A!w^%|!w^3S3}Q!$qu$3z!{~%^S3~!}#$!#=[$!uS21UQ3lQ!{M3f0Q!zp<S40!v-+gQ4!za-!s3,!~@%p!z^$S41!s:-n!z]23l!zY$S4!#U+$!zM&f0Q!z15i2N1z!z4$NQ!uI&t!uI<f0!}o23r!uI?3!uI/3!uI/!s3&!u;-f0!u:+!u+1!t2$!u,&S44O!|91!u'+Y!wN>m!u+4f0!u'<5!u'/5!u'/5!wN-f0!#3,13m!u6%!tp61k!td5s!w,$!}c03|!u<$!|}946O3S4!#?q$cffQ46O2S4!#kp$d!s6+9!t^-Y!|A$S4:!s:-t!|?$S4;!s:-s!|=$S4<!w;$!|1'3|Q3|O3S4=O2S4>O2S4?O2S4@O2S4AO2S4BO2!uP$!#>n$s!v:&!s4%tO2S4C!t3,14!uh%!$ZM'S4D!sU,!u}%O2S4E!s;-Z!s;'F!sn0!vR0!$;u'S4G!sL-!va$!t8+!#Tw$!s~%Z!v{-O2S4!#X<$_!sV'OO2S4JO2S4K!sX'X!wQ+!t@&!t}-L!t$-DQ3YO2S4MQ13Q!#M/%S4NO2S4O!sJ-|O2S4P!sJ$|!#<i%3Y!{A%QO2S4RO2S4SO2S4TO2S4UO2S4VO2S4WO2S4XO2S4!t5$ZO2!#Zh8h!ti%[!#Zh/!#p<+!#TI,jO!#TI&!#Zt+4\!#Zt2k!#Zt54]!#Zt8k!sx2!sR$^!tj&3ZO2S4_!tf-4!sZ&!#?Y%!tn1!sC$l!sC+S4`!ty3a!ty1!sW$m!sW&S4b!u+5c!u+64bO2S4d!u'3e!zG-4!#ZZ'!%-S,!t7$VflO1O3Q3L!tq%fO2S4gQ13Q4fQ4`O2S4h!sl-V!s\%!#=J'4iO2f6!t50n!t52o!t5%n!#]-$!w-'nO!$%o'S4j!#O?$Q1\!sT%!sd-p!sd%o!sd1o!sd'!w10o!w1+O2S4k!uv-!st'q!st%pO1O3S4lO2S4m!ub$l!#^p$4n!ub0q!ub1oO2f?!sy3s!sy%rO1O3O2S4pQ!#_{-t!sD%s!#_{+4q!tf-\ft!t%%r!s\$!s5$!u\,!sB$O2S4s!td0u!td1tO2fD!sw,v!s<%u!sw&wO1Q2[O2S4vQ1BQ3R!s>$!#VE%!~>$w!t'0y!t'1xO2f!};-z!s<%y!sk&{!sk+z!#`1=!s~$~!s~1{!#`AG4Q1Vp+01D!sc1|!#y50N!#`Q/4}!#`Q4p+01HO!#`T-4~Q!#X{W!#`J,!#r[F!#Y41!u9+50O3S51!#XHN!#gH'4f!v'-!#X54!vO$IO1f}!#X8/Ki2O3H1!#3O$Oi2P2H9!s2$P!#WqG!#Xqq!#Xk~!#XkNi2Q!#nx%7!s7$Qi2R!s7&8!s7$RQ1kQ4CQ4Z!#:I/4[Q4\Q4]Q4^Q4_Q4aQ4cQ!#6p$4gQ!#60+XQ1I!#60152O2S53f6Q4jQ!#4S$4mQ!#4#+!sY$!#4#054O2S55f?Q4pQ!#3F$4rQ!~t,!sY$!~t156O2S57fDQ4uQ!~Y+!~J,!sY$!~J158O2S59fIQ4yQ!~/@!sc$!~/15:O2S5;!~2FXQ1I!~255<O2S5=!~5+4}Q!}Y[!$%68!#|CBQ2{Q!$$U,S5>!#~;B!~iPg01B<S5!#En$1Q!~^%@!#d`&5AO8!~cH!#I,%!#{h05BQ3W!v}+f2!~|8!#3&/I!#3&%p+01AfyO3S5C!#32-!#3'$!~}~!~}~!~}o!~r%!~g-DQ4Y!~gR!#Ik&4iQ52!#J['!~]6!sO+oQ54!sO,!~S5!sO+tQ56!sO,!~I5!sO+xQ58!sO,!~??!sY+{Q5:!sY,!~5?!sY+|Q5<!sY0!~$1!s%+2\Q2]Q2^!$5z$g01B!s-&CH!s-&i!z~&!$60&cO2O3Q2gO3Q2hO2!~s'O3S5D!#w%+k!sR$mf!s1+!s+%lQ1@f4O2S5Ef4g01DGS5F!}c$O4S5Gf3Q!s5+O4S5H!#3fw2!#3f1!$2xe!$4u$2yQ19!~J$!#3R&I!t&`!#@A'32!$6+%!$4{&S5J!$4~f!tw,K!#s,I!t`$51Q!#6<%2!#6<%L!tn2!$4q&!#6E@!s+$=!s+$>i2S4__x!$0K$SQ!zb/!#6h$1!#6h2MQ3;!{X+f2f3O2f4O3S5N!s?/Q14f4!#7++Q1Xf5!#7;-f6O3!#7?1!#7K1!$3`-!s+$Sf0!#FF%I!$3i'!#7l&!#Cz+!#7v$=fufyO8!#7w~!#7w~!#7w~!#7w3EQ4X!#C`WY!$-b$!#CM;Yfq!sF$!#C::Yfu!sF$!#C#:Yfy!sF$!#BlDYf~O!$/$HY!#BV%!#MU,!#7D$3VQ!$+s$Y!#J[&q!#J[0!yV~!yV~!yV~!yV'FQ4W!yVXZ!yVBZ!yVBZ!yVBZ!yVLZ!yVLZ!yVDZ!yV'm!yV~!yV~!yV~!yV9GQ4V!#E#Y!#41$!y`+!#gl%!#E/=!#4B$!yq+!sW'!#E7<!#4S$!z&+!sW'!#E?<!#4d$!z;+!sW'!#EGF!#4u$!zL+!sa'!#EOF!#5-'!z`/!sg-!#E]91@Q!#DlJ5O2S5Of4!#DX+!#Dd0!#Dav!#Ce+!%m:&O2S5P!#Q^3Q!#BsB!#D?D!#C_g5P!#C_'R!su+5J!#BtT!s+$Si2T4__x!$Ls$T!x#3!#B}$3!#B}0!#4U$!ws%SQ5N!s6&6O2S5T!#C<+4f5!#BaX!s+$T!#Bg-!#SP,!#ul$!#5V&!#<8+!#Bq&ifyO9!#5i~!#5i~!#5i~!#5i3HQ4U!#5iW^fm!#v1'!#5];^fq!sK,!#5Q:^fu!sK,!#5E:^fy!sK,!#59D^f~!sU,!#5,D^!#4x%!#SUD!#4s4!s+%nf2!#4^,!sC'5G!#4u-!#4i~19O2S5U!#RWQ!#Qub1Q2{!#Ps-V!#51fU!su&!#5-+V!#5-Z!x%03:!#PE'f2f3O3Q5S!s5&4f5!#P3`!#4J0I!yh&!#4@,e!#P3~!#P3~!#P3~!#P37KQ4T!s/$IQ4J!#IdTZ!#C-$_!#Ih>Z!#By$_!#Il>Z!#Bl$_!#Ip>Z!#B_$_!#ItHZ!#BR$_!#IxH!#B;&Q1_!#J#9p-0!{@&!$X-3!#B=+!#_c,W!#vmC5!~aX!#\V0Xg01De!sX7f4O6S5Y!~7/X!~1Ii2U4__p!$db$U!un,1BQ1Cf0f1O2S5Zf2O2Q1Cf1f2O2S5[!}t:Uf!#@J$_!#?3-O2!s7,!#Mo,aO4!}j~!}j~!}j~!}j3!}XT_!#>x&O!}V;_!#>u&O!}T;_!#>r&O!}R;_!#>o&O!}PE_!#>l&O!}NE_!#>i,O!}IM!}4\5YQ5X!|BV!|:5f2Q5ZO2Q!|$D!#G~+!{y'!#OH%!s7,!|$~!|$~!|$~!|$6O4Q1kQ4LQ4S!|3UX!|6&!#Vp'!#d3AX!|D&!#Vo'!#dCAX!|R&!#Vn'!#dSAX!|`&!#Vm'!#dcKX!|n&!#Vl'!#dsKX!||,!#Vk-!#e1=!#Cr'!#;X3o!$e/_!$#1'32O3Q!%#[-S5\!}Q,\!#ExN!t{,!ub$!#:e$!#:b%Q1X!#:e$f3!$3:0!#E\-!#gi-!}k7f]!#:\~!#:\~!#:\~!#:\11kQ4OQ4!s/%MQ4N!#h-V4bO2S5]!#h,;4Q15!}S%;O2S5^O2S5_!#h;;!sT$u!sT+`O2S5a!#hI;!sT$y!sT+!tX$c!#hWE!s^$~!s^+dO2S5ef!$=|G5!}K+!sa$fO2S5gf!$2ke!$=FQ\!}:+h!$='O3a!$<w4!#O/&!$w:1!#Cy~!#Cy~!#Cy~!#CyR3Q4b!$uV$!|-53Q5^!sB%!{t53Q5`!sB%!{b53Q5!sz&!{P?3Q5d!$wRD3Q5f!$wF0!{%_!$vM+3^!zTG3`Q13Q!$u\:p!#VD+G!zW~!zW~!zW~!zW4!#BP%PQ4Q!#xuW4Q1\!#BS$!$R2,nO1!$SP%!$R2-mO!$tv&5i!#yO=!sx$q!sx2r!sx%q!sx1q!sx,j!#z%=!sx$u!sx2v!sx%u!sx1u!sx,k!#z[=!sx$y!sx2z!sx%y!sx1y!sx,l!#{5G!t&$~!t&1p+0!|E$!$Pv$!t,/~!t,,m!$Q%J\!#:''!t01EO1!$QF+!t3-!#Di'!t6%n!#Dr<!#YO@!#f_%E!#tJQ!$Q=Lg01EIS5oQ!$:0%zO3O3S5p!#;;'q!#f\C!#t\D!#sC,q!#e9e!w]'f0Q1e!#F@$O2S5rO!$yh%f4!#sK15S!sZ,3Q1e!%CQ&S5sO2!#eaP!$6_+!xX-IO1O2S5t!y10JO!$7+,O3S5u!y]&IO1f!sm$AfyO7!#6l~!#6l~!#6l~!#6l-!#>ES5iQ4d!#>E:j!w~&5^O2!#>M:!$~z&5`!sJ$!#>U7l!sJ'b!sJ$!#>]Am!sT'dO2!#>eDn!sT'fO2!#3>?!#3A<!#3<&2Q5O!#s/$n!#3<a5pQ36!#pD+S5v!#q;C!#sl\7Q!%Uy&!|f$w!$GOt5w!#r]3v!#4HX!s+$!$$[43Q5r!%PM$?Q1@f5!#4@2T!sI$sf6!#4/N!s+$T!#4564!#s'-!$n5$5tQ!#3y/H!#3y&!#s#~!#s#~!#s#~!#s#/O4!s$7Q!$ki+VQ46O1S5xO!$xl,1I!s<&!%'n04Q5xQ5y!$Rc'!sW-Y!sW&z!sm0Z!s<&{!sm3zQ5{!$4s'!sA-^!sW&|!t0/!su$5{Q1_!sD&}!#[9$5}!#gy%!tB,XQ5}!t%$Q!tX+!t[+5!sd&~O2!zo$~Q1!%nM3!sI%60!sI%6!&B>&5~O2!s$;eQ47eQ1kQ48Q4B!%0@&@Q5z!$y}&!uW-5{Q!$zC%3S6!%+M,5|!${Y%O3S6!vJ-5}!$zz%O3S6!&ym'`!tu$!%#`&3S64O2S65O2S66O!%]\$@!tK'2Q1kQ61Q66!s>'Z!s>-2Q65!s>'^!s>-3Q64!s>'!$|x%!s5'!tC%2!ya,kQ49Q4A!$[~ZbQ1eQ1;Q5!vl$!#Y]%!#Jq&;!$h/%!w1$!$>;>5^!sm'4!sm-q!sm/!#JM&!$>Q>5`!sm'6!sm-u!sm/!#JB&!$>g>5!uK+8!sm-y!sm/!#J7&!$>}H5d!sw':!sw-~!sw/!#J%&!$?;H5f!sw'<!sw,!#J7-;!$i>+!s},!#=S3!#qk>!$Y}E\Q!#H|%[Q5LO3!$X@$!$ZA'!sB+32O3O3!#;+&!#:sE!tl&!ud+3_!uJ'X!$sd0!up$f0!sD%f!u`&!#:Q-!#:?0!#GH+!#9n~!#9n~!#9n~!#9n-!z$-~!z$'y!zy-f!zy/f!yz'eQ49!#6J$:Q4@!#3x%3Y!#4C$4;Q4?!s:'t!s:&<Q4>!s:'s!s:%3{Q4=!#H9S1D!#3q'!#H=7!sF%!#r~:!sF'!#rn:!sF'!#r^D!sP'!#rND!sP&p!#r8<!#_sT!$rup6!%r=+!$r_H!$rI%3Q1Df!$r<7Q!$r#~!$r#~!$r#~!$r#2!{t%|!#=:+!#=@%3xg01ElS67Q3!$rERBQ5]Q!#hg$2JO2!|38BQ5_Q!#ho$!sJ&!|75BQ5a!sJ$`!sJ'!|;5BQ5c!sJ$!t:+!|??BQ5e!sT$d!sT'!|C?BQ5g!sT$f!sT-!|Dc!$7VC6!%`U+!|nN!$-^:h!t?B\Q36g01GV!uD$!%0i$gO2g01H9Q1<!#Da$8!}O'!}QJ13f0Q1>O2!}X$!%<$+f2!#u'$69O!#GZ$9!vw&!}s5!#s</<f=O3!~&~!~&~!~&~!~&2O2O6Q3uQ67Q3t!}hU3!{P$2!}h@5!sJ$4!}h@7!sJ$6!}h@9!sJ$8!}hJ;!sT$:!}hJ=!sT$<!}h<!s%+!$|i0!$|M&!&4=$e!#Yy$!sA'f!sJ4!&<M%gO3!#E`$!$|x/!#F`+H!#i$`zQ36Q!}4+!#h=C!#<~C!${Vh2Q31!$yf1!#>GN!ti:K!#4yCA!#`8A@!vL0!${K+!#k>d3f!{~%Q5M!$QL'!$^}$3O2f5O3Q3;Q5T!#5A,Xf6!%78,6:!#5F%:!#5F8!s+;!$R7C!$R,%!#k4&!#KE+f2p!${F+f}O:!#6<~!#6<~!#6<~!#6<4wf1O6Q3}eO4O4i2V2R!t'%Vi2W2EW!s2$W!t7+1!t-$1!u}3i2X2Hb!s2$Xi2Y3R1!$M1$Yi2Z3R!%De%Z!t}21!uK2Hi2[2R!%E,$[!sRE\2R!&$%$\!tl?!sR%]2R!&$I$]!sRE^2R!&6F$^!sRE_2R!$hq$_!sRE`2R!%,A$`!sREa2R!yq%a!sREb2R!%L'$b!sREc2R!w_%c!sR=i2d2N!zE%df0O1i2e1bi2f1ri2g1ei2h1nn10212e12f01021012g1112!&:;$ei2i2r!y0%i!'cn$!'cz0!'dl$g01HWQ1Pf6f5f4O3S6;O1S6<O1S6=Q1DO2Q1OQ1NQ6;O2Q1RQ1NQ1SQ1TQ6;!%m4'Q!sV%>!%0=-WQ1XQ6=!#Wn,1Q1Y!sP$Q1Z!s-&!%m,%!s4&!%m-+g01JAQ6;O1O1Q6>O3Q15!t3&?O2!%qA,6?!#kD$1Q1^!sl&_!s-&`!s-$!'cJ6!%x~4!'c@$9f8!%q^57f!%i{+!s2,!#70$!'c6-7O!#lx%!%m5/!sG%XQ!'_W&!v++!%mE/!sm+V!sL8!#Su&7!vy%!s[%!%r1-!s[$!$'m,8O1!sr&!$&f-7!#Wh%!&X%=S6@!v3,0Q1Pf7f6f5!v3%!uI'!'k7%3O2S6AQ1i!'bTBe!z=+g01Kk!xF$Q6@Q!scIi2j4Hinp!tq$ji2k3HNI!s3$ki2l3Hb!#4-$li2m2HR!s2$m!s+$fi2n1c!s1$ni2o1s!s1$oo").
Qed.


  Lemma NEEDBITS_k_run : forall k n s c r, RINV r -> 0 <= n <= 56 -> n <= ir_bits r + 8 * Z.of_nat k ->
    arr_len (ic_input c) = NI -> (forall i, 0 <= i < NI -> 0 <= arr_get (ic_input c) i < 256) ->
    match NEEDBITS_k k n (mkW s c r) with
    | ARun _ w' => exists r', w' = mkW s c r' /\ RINV r' /\ same5 r r' /\ tcons r r' /\ n <= ir_bits r'
                   /\ (ir_bits r' = ir_bits r \/ ir_bits r' < n + 8) /\ ir_have r' <= ir_have r
                   /\ hpre (ir_hold r') (ir_bits r) (ir_hold r) /\ ir_bits r <= ir_bits r'
    | ALeave w' => exists r', w' = mkW s c r' /\ RINV r' /\ same5 r r' /\ tcons r r' /\ ir_have r' = 0
                   /\ ir_bits r' < n /\ hpre (ir_hold r') (ir_bits r) (ir_hold r) /\ ir_bits r <= ir_bits r'
    | ARet _ _ => False
    end.
  Proof.
    induction k as [|k IH]; intros n s c r HR Hn Hk HNI Hinp.
    - pose proof HR as HR'. destruct HR' as (_&_&_&_&_&_&_&_&_&R10&R11).
      cbn. exists r. split; [reflexivity|]. split; [exact HR|]. split; [apply same5_refl|]. split; [apply tcons_refl|]. cbn in Hk. split; [lia|]. split; [left; reflexivity |].
      split; [lia|]. split; [apply hpre_same; exact R11 | lia].
    - pose proof HR as HR'. destruct HR' as (_&_&_&_&_&_&_&_&_&R10&R11).
      cbn [NEEDBITS_k abind gr w_r]. destruct (Z.ltb_spec (ir_bits r) n) as [LT|GE].
      + pose proof (PULLBYTE_run s c r HR ltac:(lia) HNI Hinp) as P. unfold abind.
        destruct (PULLBYTE (mkW s c r)) as [u w1|w1|rc w1]; [| | destruct P].
        * destruct P as (r1 & -> & HR1 & S1 & T1 & B1 & H1 & N1 & Hpos & Hh1).
          pose proof (IH n s c r1 HR1 Hn ltac:(rewrite B1; lia) HNI Hinp) as Q.
          destruct (NEEDBITS_k k n (mkW s c r1)) as [u2 w2|w2|rc2 w2]; [| | destruct Q].
          -- destruct Q as (r2 & -> & HR2 & S2 & T2 & B2 & C2 & Hh2 & M2 & L2). exists r2. split; [reflexivity|]. split; [exact HR2|].
             split; [exact (same5_trans _ _ _ S1 S2)|]. split; [exact (tcons_trans _ _ _ T1 T2)|]. split; [exact B2|]. split; [right; destruct C2 as [C2 | C2]; lia|].
             split; [lia|]. split; [| lia].
             apply (hpre_down (ir_hold r2) (ir_hold r1) (ir_hold r) (ir_bits r) (ir_bits r1) ltac:(lia) M2). unfold hpre, htrunc. rewrite Hh1. apply pull_prefix; [lia | exact R11].
          -- destruct Q as (r2 & -> & HR2 & S2 & T2 & Hz & LT2 & M2 & L2). exists r2. split; [reflexivity|]. split; [exact HR2|].
             split; [exact (same5_trans _ _ _ S1 S2) |]. split; [exact (tcons_trans _ _ _ T1 T2)|]. split; [exact Hz|]. split; [exact LT2|]. split; [| lia].
             apply (hpre_down (ir_hold r2) (ir_hold r1) (ir_hold r) (ir_bits r) (ir_bits r1) ltac:(lia) M2). unfold hpre, htrunc. rewrite Hh1. apply pull_prefix; [lia | exact R11].
        * destruct P as [-> Hz]. exists r. split; [reflexivity|]. split; [exact HR|]. split; [apply same5_refl |]. split; [apply tcons_refl|]. split; [exact Hz|].
          split; [exact LT|]. split; [apply hpre_same; exact R11 | lia].
      + cbn. exists r. split; [reflexivity|]. split; [exact HR|]. split; [apply same5_refl|]. split; [apply tcons_refl|]. split; [lia|]. split; [left; reflexivity |].
        split; [lia|]. split; [apply hpre_same; exact R11 | lia].
  Qed.

  Lemma NEEDBITS_run : forall n s c r, RINV r -> 0 <= n <= 56 ->
    arr_len (ic_input c) = NI -> (forall i, 0 <= i < NI -> 0 <= arr_get (ic_input c) i < 256) ->
    match NEEDBITS n (mkW s c r) with
    | ARun _ w' => exists r', w' = mkW s c r' /\ RINV r' /\ same5 r r' /\ tcons r r' /\ n <= ir_bits r'
                   /\ (ir_bits r' = ir_bits r \/ ir_bits r' < n + 8) /\ ir_have r' <= ir_have r
                   /\ hpre (ir_hold r') (ir_bits r) (ir_hold r) /\ ir_bits r <= ir_bits r'
    | ALeave w' => exists r', w' = mkW s c r' /\ RINV r' /\ same5 r r' /\ tcons r r' /\ ir_have r' = 0
                   /\ ir_bits r' < n /\ hpre (ir_hold r') (ir_bits r) (ir_hold r) /\ ir_bits r <= ir_bits r'
    | ARet _ _ => False
    end.
  Proof.
    intros n s c r HR Hn HNI Hinp. unfold NEEDBITS. apply NEEDBITS_k_run; try assumption.
    destruct HR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & R10 & _). cbn. lia.
  Qed.


  Lemma DECODE_k_run : forall k p index need NB s c r, RINV r -> 0 <= NB <= 56 -> NB <= ir_bits r + 8 * Z.of_nat k ->
    (forall h, 0 <= h -> need (code_at s p (index h)) <= NB) ->
    arr_len (ic_input c) = NI -> (forall i, 0 <= i < NI -> 0 <= arr_get (ic_input c) i < 256) ->
    match DECODE_k k p index need (mkW s c r) with
    | ARun here w' => exists r', w' = mkW s c r' /\ RINV r' /\ same5 r r' /\ tcons r r'
                      /\ here = code_at s p (index (ir_hold r')) /\ need here <= ir_bits r' /\ ir_have r' <= ir_have r
                      /\ hpre (ir_hold r') (ir_bits r) (ir_hold r) /\ ir_bits r <= ir_bits r'
                      /\ (ir_bits r' = ir_bits r
                          \/ (ir_bits r + 8 <= ir_bits r' /\ ir_bits r' - 8 < need (code_at s p (index (htrunc (ir_hold r') (ir_bits r' - 8))))))
    | ALeave w' => exists r', w' = mkW s c r' /\ RINV r' /\ same5 r r' /\ tcons r r' /\ ir_have r' = 0
                   /\ ir_bits r' < need (code_at s p (index (ir_hold r'))) /\ hpre (ir_hold r') (ir_bits r) (ir_hold r) /\ ir_bits r <= ir_bits r'
    | ARet _ _ => False
    end.
  Proof.
    induction k as [|k IH]; intros p index need NB s c r HR HNB Hk Hneed HNI Hinp.
    - pose proof HR as HR'. destruct HR' as (_&_&_&_&_&_&_&_&_&R10&R11).
      cbn. exists r. split; [reflexivity|]. split; [exact HR|]. split; [apply same5_refl|]. split; [apply tcons_refl|]. split; [reflexivity|].
      cbn in Hk. pose proof (Hneed (ir_hold r) ltac:(lia)). split; [lia|]. split; [lia|]. split; [apply hpre_same; exact R11|]. split; [lia|]. left; reflexivity.
    - pose proof HR as HR'. destruct HR' as (_&_&_&_&_&_&_&_&_&R10&R11).
      cbn [DECODE_k abind HOLD gr gs w_r w_s].
      destruct (Z.leb_spec (need (code_at s p (index (ir_hold r)))) (ir_bits r)) as [LE|GT].
      + cbn. exists r. split; [reflexivity|]. split; [exact HR|]. split; [apply same5_refl|]. split; [apply tcons_refl|]. split; [reflexivity|]. split; [exact LE |].
        split; [lia|]. split; [apply hpre_same; exact R11|]. split; [lia|]. left; reflexivity.
      + pose proof (Hneed (ir_hold r) ltac:(lia)) as NH.
        pose proof (PULLBYTE_run s c r HR ltac:(lia) HNI Hinp) as P. unfold abind.
        destruct (PULLBYTE (mkW s c r)) as [u w1|w1|rc w1]; [| | destruct P].
        * destruct P as (r1 & -> & HR1 & S1 & T1 & B1 & H1 & N1 & Hpos & Hh1).
          assert (PF : forall h2, hpre h2 (ir_bits r1) (ir_hold r1) -> hpre h2 (ir_bits r) (ir_hold r)).
          { intros h2 M2. apply (hpre_down h2 (ir_hold r1) (ir_hold r) (ir_bits r) (ir_bits r1) ltac:(lia) M2). unfold hpre, htrunc. rewrite Hh1. apply pull_prefix; [lia | exact R11]. }
          pose proof (IH p index need NB s c r1 HR1 HNB ltac:(rewrite B1; lia) Hneed HNI Hinp) as Q.
          destruct (DECODE_k k p index need (mkW s c r1)) as [h2 w2|w2|rc2 w2]; [| | destruct Q].
          -- destruct Q as (r2 & -> & HR2 & S2 & T2 & E2 & B2 & Hh2 & M2 & L2 & D2). exists r2. split; [reflexivity|]. split; [exact HR2|].
             split; [exact (same5_trans _ _ _ S1 S2)|]. split; [exact (tcons_trans _ _ _ T1 T2)|]. split; [exact E2|]. split; [exact B2 |]. split; [lia|].
             split; [exact (PF _ M2)|]. split; [lia|].
             right. destruct D2 as [D2 | [D2a D2b]].
             ++ assert (EB : ir_bits r2 - 8 = ir_bits r) by lia. split; [lia|]. rewrite EB. pose proof (PF _ M2) as PM. unfold hpre in PM. rewrite PM. exact GT.
             ++ split; [lia | exact D2b].
          -- destruct Q as (r2 & -> & HR2 & S2 & T2 & Hz & LT2 & M2 & L2). exists r2. split; [reflexivity|]. split; [exact HR2|].
             split; [exact (same5_trans _ _ _ S1 S2) |]. split; [exact (tcons_trans _ _ _ T1 T2)|]. split; [exact Hz|]. split; [exact LT2|]. split; [exact (PF _ M2) | lia].
        * destruct P as [-> Hz]. exists r. split; [reflexivity|]. split; [exact HR|]. split; [apply same5_refl |]. split; [apply tcons_refl|]. split; [exact Hz|].
          split; [lia|]. split; [apply hpre_same; exact R11 | lia].
  Qed.

  Lemma RINV_drop : forall r n, RINV r -> 0 <= n <= ir_bits r ->
    wrap32 (ir_bits r - n) = ir_bits r - n
    /\ RINV (irset_bits (irset_hold r (Z.shiftr (ir_hold r) n)) (ir_bits r - n)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflateInvRun ()) [] "#%g>p%1p%2p%3p'2g003TS10g00;TS11g005BS12p,2NIp,2NOf1O3g00?IS1!s-$dS14g00@@S15f1O2S16Q14f1g007dS17f2O1O2O2Q13Q14Q15g00QCS18f3O1!s=1BhS19!s=+g00;:S1:Q!tT$7GS1;Q!s\%Q!sL'!td$O3!sj/U5S1<!sD%S1=!s@/VbS1>!tC-:Q11Q1;Q!sU%Q!sB'!u[$!sz&!tJ&]KS1?f3O1!t>/!t#%!s[$g00_7S1@!t''4Q!s2%!sq%!ur+g00TXS1A!sD&!t@+!tP&!sM&!u#&Q17!s;%g006kS1B!s7&g009RS1Cg00:0S1DQ!s%1g00:US1EO1O1S1FO1!s/%G!s,%H!wO3Z7S1I!tK'BQ!s2%g00hMS1JQ1C!s{$!ss&K!ta+!s$9!vP/S1S1LQ1AQ17f4O1f3O2S1MO1Q1MO3Q!ye/g01MYS1Ng01OJS1Of4g01Q;S1PQ1I!sb'O2Q1MO2O3O2f1!v>'8f5!yW0Q19f6!xL58f6!yH%6!yH7Q1<!s[-!s8%>!sm7!sM$!sB+!y;3Q1?f6!y6+S1Q!y90!s`$@!s|'4!s2&!y42!vL$@!t40!tk1!y/-6!ww+!s2$Q!xG2Q1I!sI-!s2$Q1JQ!x0%6!x0B!vi'7!vi77!vi%7!vi;7!vi4!sm6!sM$!sB+!vi77!|y9!s]$@!sy'4!s2&!vf+S1R!vi0!t4/!tk1!vi-7!vi-7!vi9!sI,!s2$!vi,7!vi;!uC-!{l'8O1f7O2S1SO1Q1S!{l2Q1NQ1Of8Q!{]%!sS&O2Q1S!{]&0!w`,9!w`7:!w`%:!w`;:!w`4:!w`7!sm$>!sm,!w`3:!w`9!s]$@!sy'4!s2&!{H9!t1/!th1!w]-:!w]-:!w]9!sI,!s2$!w],:!w]'S1T!w`>!vU$;!vU%;!vU;;!vU4;!vU7!sm$>!sm,!vU3;!vU9!s]$@!sy'4!s2&!vU9!t1/!th1!vU-;!vU-;!vU9!sI,!s2$!vU,;O!{48!u>-!{2'<O1f;O2S1UO1Q1U!{29<!{2&!sS&O2Q1U!{2,!wI-=!wI%=!wI;>!wI4>!wI7>!v>%>!wI;>!wI9!s]$@!sy'4!s2&!wI9!t1/!th1!wI->!wI->!wI9!sI,!s2$!wI,>!wI>!v,'?!v,4?!v,7?!tz%?!v,;?!v,9!s]$@!sy'4!s2&!v,9!t1/!th1!v,-?!v,-?!v,9!sI,!s2$!v,,?!v,7!u<-!zN'@O1f?O2S1VO1Q1V!zN9@!zN&!sS&O2Q1V!#6Z2<fA!v|4B!v|7B!uq%B!v|;B!v|9!s]$@!sy'4!s2&!v|9!t1/!tA&!v|5B!v|-B!v|9!sI,!s2$!v|,B!v|<!uq'C!uq7C!tf%C!uq;C!uq9!s]$@!sy'4!s2&!uq9!t1/!tA&!uq5C!uq-C!uq9!sI,!s2$!uq,C!uq5!u:-!ym'DO1fCO2S1WO1Q1W!ym9D!ym&!sS&O2Q1W!ym3>fE!vh7F!u]%F!vh;F!vh9!s]$@!s]%!vh&F!vh;!t1/!tA&!vh5F!vh-F!vh9!sI,!s2$!vh,F!vh@!u]$G!tR%G!u];G!u]9!s]$@!s]%!u]&G!u];!t1/!tA&!u]5G!u]-G!u]9!sI,!s2$!u],G!u]3!u8-!yE'HO1fGO2S1XO1Q1X!yE9H!yE&!sS&O2Q1X!#;\5<fI!uI%I!vT;J!vT9J!vT%J!vT-J!vT;!sR$>!sR'<!s/'!vT1J!vT-J!vT9!sI,!s2$!vT,J!vT>?fK!u89K!u8%K!u8-K!u8;!sR$>!sR'<!s/'!u81K!u8-K!u89!sI,!s2$!u8,K!u81!xd6LO1fKO2S1YO1Q1Y!xd9L!xd&!sS&O2Q1Y!xd3?fM!v/9N!v/%N!v/-N!v/;!sR$>!sR'<!s/'!v/1N!v/-N!v/9!sI,!s2$!v/,N!v/6!tw'O!tw%O!tw-O!tw;!sR$>!sR'<!s/'!tw1O!tw-O!tw9!sI,!s2$!tw,O!tw/!w~6PO1fOO2S1ZO1Q1Z!w~9P!w~&!sS&O2Q1Z!w~,!un'Q!un%Q!un-Q!un;R!un%R!un'R!un7R!un-R!un9!sI,!s2$!un,R!un4!tI'S!tI%S!tI'S!tI7S!tI-S!tI9!sI,!s2$!tI,S!tI,!w76TO1fSO2S1[O1Q1[!w79T!w7&!sS&O2Q1[!#<</!u@$U!u@%U!u@'U!u@7V!u@-V!u@9!sI,!s2$!u@,V!u@2!s}-W!s}-W!s}9!sI,!s2$!s},W!s}'!v=6XO1fWO2S1\O1Q1\!v=9X!v=&!sS&O2Q1\!zN3!tt$Y!tt-Y!tt9Z!tt-Z!tt/Z!tt'g01Q[Q1If!wx$7f[O1fZfXg00jUS1]!sU$CQ1GO1S1^O2S1_!su$5Q1KO2S1`!t:'^!t6&5!t2'!sS$aO2pB1000!s+%S1b!sV'!sd$cg00k=S1dg00kYS1e!s`%f1O3pB0000i202HapB0120S1fQ1cQ1d!si'!t'/!sF$gQ!u#&7f]!uo%!tm+7f^!v%+!tq+7f_O1O2S1h!tu1!t5'!t]%7f`O1!ta,!t[%!tX1J!sO,O2!td1!wU0_!wU-_O1Q1h!x/+`!x/&f4!sU,a!sU-b!x+/b!t6%!x|0c!x|-c!ss&!s5&d!t&'9!sU,e!sU-f!sF&p,4NO3!s},!#54%S1iQ1B!za&aO2S1jO2S1k!sN$iQ1j!sm&i!t5'0!s=%p,4NI!su2IO2S1l!su&I!su&mO2S1n!sN$lQ1m!su&n!su-!s=%`fDf0f<O2i211!y+%1!xR$!xC1r!wL+!sF$1g0111S1og00l]S1pO!s8$QS1qQ!s3&2OS1rQ11!#oA$sg012mS1tQ11!sE$3KS1ug013oS1v!s;'4ZS1wg00GcS1xQ1xg0159S1yg016=S1zQ!sQ&Q1wQ!sG$Q!sB%aS1{!tc%7LS1|!~~$EO2S1}g01;nS1~g019;S20!sA$HO2S21O4g00MHS22O7S23g019^S24Q1xO1Q23O8g01<U!tA,yO2S25g01=7f0f2g00ibg00EVS26g01=iS27O2Q1:Q!s6$>If0f2O2Q27O3dg01?5!tK$5f1O3O4S28i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!wj$!sr%Bf0!zR'f!uN'9!|8-5f0Q17fsO1!xP%67__arith!sx$6i277__sat34!s7$7i282H6!t/$8i292H5!s2$9f1f0O2n20010!s#$12!s/&!s^$1i2:2H4!sR$:i2;2H3!s2$;!s^E<2H2!sR$<i2=2H!uS%=!s^=i2>2H!#36$>i2?1H!s1$?!sW?@!uZ&3!tB$@!u`'A!s=&5!s7$Ai2B!s7&6!s7$Bf0O6!#9e5[O1fZO2S2:O1Q2:O!#;'-P!#8B%!sG%;!~j%2;!|T&2:O!#={<\O1f[O2S2<O1Q2<!s}5!sG+=!s}&=!s}'<!s{<]O1f\O2S2>O1Q2>!#;a8]!t/&!sS&O2Q2>!#H12!sw'^O1f]O2S2?O1Q2?!tt5_O1f^O2S2@!tt&@!#3I&!sf$!sE&!u#'!#U>'8f0!#69$!s5%9f1!s5%!#O='8f2O1Q19!#{Z$!#Ic'=!sX'>f4!sX2<f5O1Q1>!#uB$p!#Oo&QQ1R!s[$AQ1@f8!sI%8!sb%<!s/'!#8P,9!#7y,9!#>N,T!sL+fk!u/$fkQ!#g1+!vV3<O1flO2S2AO1Q2A!vV5=O1fmO2S2B!vV&B!vV0!sE&!xW<>O1fnO2S2CO1Q2C!xW9>!t:&!sS&O2Q2C!xW%i2C2RGpB112Ci2D2EW!s2$Di2E2Hn!s2$Ei2F3R11!s3$Fi2G3R1!#3j$Gi2H2R9!s2$Hi2I2R8!s2$Ii2J2R7!s2$Ji2K2R6!s2$Ki2L2R5!s2$Li2M2R4!s2$Mi2N2R3!s2$Ni2O2R!#9d$Oi2P2R!tG%Pf`!un$!s%;!yd&g00OUS2Df8f7f6f5f4f3f2f1f0O9!y~0Q2Df9!sL3!sJ'!z;,Q2Df:!sO3O9S2E!zS$Q2E!zT0!t'%<Q2Df;!s^3!tO1>Q2Df<!sL3!tO4!sq$=!sO3O9S2!#]=$Q2!#^I0!#Rv%Q2Df>!s^3O9!#S304!tT&?!sQ3O9S2!#\9$Q2GO1S2H!u-%2Hp!#N_+!|W&Q2Df@!si3O9S2!#Z'$Q2I!|p&!s0+!|q,Q2DfA!sd3O9O1S2J!{s&J!#HU5Q2DfB!s_3O9S2KO1S2L!s`&L!#@P'Q2!#W9'!}q,|!}q%|!tU&C!sx3!wP%!~-4Q2Df!sT4O9O1f}O2S2MO1Q2M!~C4Q2DfE!s^3O9S2NO1f~O2S2O!u+&O!~[/Q!sF'!s$%g00iGS2P!ta/fAp+01@O2S2QO1Q2Q!~_8Q2DfF!tP3O9S2RQ1PfB!si+SO2Q2QO2S2TO3S2Uf1Q2P!vO&F!v\/EO2S2V!#4=,;fFfE!{o+S2W!sR,DO2S2X!s6,CO2S2Y!sb0DfC!{&+S2Z!sB+f@!sw+[!s;$3Q14fCf?O2S2\Q14f?!zP&S2]O2S2^!t5'Af?fCO2!tK%_!sb+Q15!uW&`!w5$Q!#Ap%aO2S2b!sJ-SO2S2c!sJ$S!#<\&QO2O2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2lO2S2mO2Q1_Q1bQ1fQ!#Mh&!uy%nQ1`Q2X!#H=-fEO2!#OI12o!#MU-fF!#MP2S2p!#MS4fFO!#MN1S2q!#O4&AfEp+01D!uD%r!#O<,AfFp+01!tS$!#I|0AfGp+01!s}$S2s!tr3t!#OI0AfHp+01GO2S2u!u#5v!#OT52uO2S2w!u'3x!|W/!s|%FO2S2yO2S2z!we$yQ2sO2S2{!yu&MO2f6!sZ,Jp+0!#3I$S2|!uK$PfKp+01IO2!uT,J!s8&!sN%}!zk,LO2S2~Q1Bf!#3V%!#bj$S3!#@O%fQO2S31f!#?u%fNO2S32Q1Bf!~$&fN!sV%!z?,fOO2S34!sJ&HO2S35!s@&UO2fBQ31Q1BfR!sB&6!#PU'!#P0-!sU$Z!#P'5!#O^-!sK$_!#OY0J!#OY$!#OT$S37!#OW1!#C&$!wE$1S38!}V$oQ1pO1Q!#OF%Q1sQ!#O2%Q1u!#NU6Q!#Nl8Q1{Q11Q!#NG%5O2S39g01:cS3:Q1}O4Q22O7S3;Q!#NH&3;O8Q25Q28!#M>$!#M2$!#M%$!#Ly$S3<!#><'f0O2Q16!#Lr-S3=f0fdf[O!sb%!#IV%i2Q2H8!sh$Qi2R2H7!s2$R!#KzB!#M4$!#M-H!#M$$!#LzD012<!#LhB!#Lb$!#L]B!#LR-!#LG$!ud'S!#LM%!s=%Si2T!s7&!vv%TQ2PQ2VQ2m!#4Y/2nQ2oQ2pQ2qQ2rQ2tQ2vQ!}H%2zQ2{Q2~f6Q2|Q!|>%2~Q!{{+PO2f=Q32Q!{]%34Q!{I+T!{I'!{??Y!{?G^!{?-37Q38Q3<Q!x_$cfZ!x_1!xY%!xS~!xS~!xSI!xH%!x=-WQ2l!x=Q!#<|'MfL!#=`'!xP6!sM'QfP!sM,!x\5!sM'UfT!sM,!xh?!sW'ZfY!sW,!xt?!sW'_f^!sW0!y$,p-!#3s$!s%,g00l=S3>Q1pg00mIS3?g00n5S3@!#\4$B_!s-%CH!s-&i!$H[$2g00n^S3A!sk%oGS3Bg00ofS3CO1O2S3DO3Q!sE$Q3CO2S3EO3g010ES3FO2!#6D&O3S3GQ!#^i,1S3H!sZ$!s+,g01DGS3IQ11O1f5Q!#_2$5O2O4f2Q!s>&O4f!s[0!sL&4O2S3Jf5!sM-3!s2,O4!#7aAg01;JS3K!sB:DeS3L!sB7f7O6!#8E@!#`%%!$MF$17oS3M!$LT%O1O2Q3:!sH&3MQ1!$%W$!#8^&NO7!#8`'!#9gUg01:@!tJ$}!tS-!xA$S3O!wj$8TS3P!tN-!sC&Q!tQ+R!#:1+RO8!#:3Bi2U4__x!#<R$Ui2V4__x!#^U$Vi2W4__x!sP%Wi2X4__x!#_Q$Xi2Y4__p!#3\$YS3S!z}5Q13f5Q14f4!$Na&!{k'1f2O2f3!#Oj+;f2f3O2f4O3!#C3-!#;_$!s+$U!s+$V!s+$!#UM$X!s+$YS3T!#sA%5p+01^O2S3U!s0$f_!|v$fcfdfPfYO8!#6d~!#6d~!#6diXQ2k!#6dQ4Q15fKO2!#6X434!#;{:S!#;{FX!#;{F]!#;{;bfX!#;{~!#;{~!#;{kYQ2j!x=WJ!x=8!#A:;R!x=GW!x=G\!x=<afW!x=~!x=~!x=nZQ2i!#A:YKfJ!#W8'!#A:=OfN!sM,!#A:<SfR!sM,!#A:FX!x+$!sW&!#A:F]f\!sW0!y$/SQ3Tf0Q!#7i/OfafbfPfV!#7i~!#7i~!#7ik[Q2h!y;VfG!#GH@fK!#GA@fO!#G:JfT!#G3JfY!#G+G!#EW+Q!#ER3!#DZ&f4Q3J!#EFE3O2S3Vf4!sM-4!#EFMQ!#EA8Q!#E<96O6Q!#D>bQ1}Q3PQ3O!#Cd'W!#Cd+W!#CdD!s+$U!s+$V!s+$W!s+$Y!#C333f4Q1!#mF$!#C0'f1f2!#C%&f2f3!#BzMY!}y3If^fPfUO7!}w~!}w~!}wl^Q2g!s/$\Q2]!#=TRfJfF!#=S614fNfJ!#Wm8fRfN!#=XBfWfS!#=WBf\!#C:&!}b8!#_]1!}+/2O2S3Xf!}d+O4S3Y!|yZ!|:D:!|:/Z!}Q;4O6S3[!}Q-3Z!|XN!|L/3Q14f0f1O2S3\f!#sr$!#LM$S3]!|7:Yf!wy$]!#;H$2f]fafTO4!|$~!|$~!|$h!{nSF!vY'!{q7J!sC'!{t7N!sC'!{wAS!sM'!{zAX!sM-!{}H!{^[3[Q3Z!znhf2Q3\O2Q!z\Caf]!#C&%f]!z\~!z\~!z\kO4Q2PQ2_Q2f!#N,TAfFfJO2!#SJ8!sG%JfNO2f!zo:Q1AfNfRO2!#S]FAfSfWO2!#ScFAfXf\O2!#Si5!#>R+!#7z7!#7p$V!#AcD!#]}AB<!#7Y&OO3S3^Q3:Q!#][,_!{Q,_!#@sN!u5-!u\$0f1O2f!$+2'!#7A&`f3!#wd/!#@V/f0fbfaf]fS!#7;~!#7;~!#7;g2PQ2bQ2e!s/$`Q2a!#VkUQ2u!{_;5Q1AfLp+01KO2S3a!#q<;Q1AfPp+01OO2S3b!#W5EQ1AfUp+01TO2S3c!#WBEQ1AfZp+01YO2S3d!#7x~!#7x+!#@[?3OQ!#y`-!#Je-!s]@9!|W$^!s]'!#8t\14!yV%!|I&5Q3`!|A<!#Ie/fP!#@Z~!#@Z~!#@Z~!#@Z9BQ2u!$Q`$!|35BQ3a!sB%!|#5BQ3b!sB%!{s?BQ3c!$S]8!$S803d!$S40!{[23>Q1pQ3?Q3@!s5$!#s>$B!s%$C!#oz&!sA%DQ3EO3O3Q!#sN0!|>e!{\G!#Ip&Q!#IR/!t6:23!|`J^Q1~Q21!|`+!#JH\6!$S-$9Q1BQ1A!#oY$!$Y3$!#S^>!#Bo$!|k&O2!|t+f<O5!|v~!|v~!|vg!#Bt%cQ2d!#:6V1PfI!$7]&3e!#:B=PfM!#:B'f!#:B=PfQ!#:B'g!#:BGPfV!#:B'h!#:BGPf[!#:B'i!#jk:Q1Pf`!#u`'jfE!#jx~!#jx~!#jxg!#74R3eQ2w!#74:f!$<2%3aO2!#7<:g!sJ'b!sJ$!#7DAh!sT'c!sT$!#7LAi!sT'd!sT'!#I-4!#@-S!#YIB1~!#YI-k!#Hf+k!#5_H!tg'B!#HZ$Q1B!#HS$!#5D4f0!$@2+_!{$&O2Q3jfDO3!{&~!{&~!{&gO4!s$7!y0$!~u%8Q2TO1S3l!$K{,Q19!s<&mO!$Y@-;Q3lQ3m!$Tt,!sW+<!sW&n!sm0>!s<&o!sm3nQ3o!$T:,!$T=-T!%$653oQ1@!sr&p!#E&$3p!#Y5%!t?,AQ3p!s~$Q!tU+!tX+7!sd&q!y[$Q3q!$S47!sI$r!sI&r!|?'q!$Fl$!s$7eQ2Ue!vn&!u8%!$R\'RO1p!$P<%3sO1Q3s!$Q#9R!$RX&!sX,O2Q3s!$\e$e!xt$C!s+$D!s+$E!s+$F!s+$G!s+$!$f^$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$Pi2Z6ir_ret!s6$Zi2[6ir_ou!s6%[i2\5ir_in!s5$\i2]7ir_bits!s7$]i2^7ir_hold!s7$^i2_7ir_lef!sh%_i2`6ir_p!sx&`i2a!sX$av!uG%ai2b7ir_nex!sH%b!$\v6i2c1in0112c01019112b12a12`12_12^12]12\12[12ZfZfVfRfNfJfFfBf>f:!st$]!sp$!|Z%!vd&!~$H!v~&!}ZB?!s+$H!sLHI!sL+1!sL>J!sLHK!sLHL!sLHM!sLHN!sLHO!sLHP!sLBEi2d2HR!s2$di2e1!zF%ei2f1r!s1$fo").
Qed.

  Lemma RINV_init : forall r, RINV r -> RINV (irset_bits (irset_hold r 0) 0) /\ same5 r (irset_bits (irset_hold r 0) 0).
  Proof.
    intros r HR. destruct HR as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11).
    destruct r; cbn in *. split; [unfold InflateInv.RINV; cbn; repeat split; lia | repeat split; reflexivity].
  Qed.

End R.





Lemma lxor_mask32_range : forall a, 0 <= a < 4294967296 -> 0 <= Z.lxor a MASK32 < 4294967296.
Proof. intros a Ha. unfold MASK32. apply lxor_bound32; lia. Qed.

Lemma icrc32_upd_range : forall c bs, Forall (fun b => 0 <= b < 256) bs -> 0 <= icrc32_upd c bs < 2 ^ 64.
Proof.
  intros c bs Hbs. unfold icrc32_upd, crc32_model.
  assert (H : 0 <= Z.lxor (crc_fold (Z.lxor (wrap32 c) MASK32) bs) MASK32 < 4294967296).
  { apply lxor_mask32_range. apply crc_fold_range.
    - apply lxor_mask32_range. pose proof (wrap32_range c). lia.
    - intros b Hb. rewrite Forall_forall in Hbs. apply Hbs. exact Hb. }
  lia.
Qed.

Lemma iadler32_upd_range : forall a bs, 0 <= iadler32_upd a bs < 2 ^ 64.
Proof.
  intros a bs. pose proof (InflAdlerExact.iadler32_upd_range32 a bs). lia.
Qed.

Lemma UPDATE_CHECK_range : forall s ck bs, Forall (fun b => 0 <= b < 256) bs -> 0 <= UPDATE_CHECK_bytes s ck bs < 2 ^ 64.
Proof.
  intros s ck bs H. unfold UPDATE_CHECK_bytes. destruct (negb _); [apply icrc32_upd_range; exact H | apply iadler32_upd_range].
Qed.

Lemma wrap8_byte : forall z, 0 <= wrap8 z < 256.
Proof. intros z. pose proof (wrap8_range z). lia. Qed.

Lemma CRC2_range : forall c w, 0 <= icrc32_upd c [wrap8 w; wrap8 (Z.shiftr w 8)] < 2 ^ 64.
Proof. intros c w. apply icrc32_upd_range. repeat constructor; pose proof (wrap8_byte w); pose proof (wrap8_byte (Z.shiftr w 8)); lia. Qed.
Lemma CRC4_range : forall c w,
  0 <= icrc32_upd c [wrap8 w; wrap8 (Z.shiftr w 8); wrap8 (Z.shiftr w 16); wrap8 (Z.shiftr w 24)] < 2 ^ 64.
Proof.
  intros c w. apply icrc32_upd_range.
  pose proof (wrap8_byte w); pose proof (wrap8_byte (Z.shiftr w 8)); pose proof (wrap8_byte (Z.shiftr w 16)); pose proof (wrap8_byte (Z.shiftr w 24)).
  repeat constructor; lia.
Qed.

Lemma ZSWAP32_range : forall q, 0 <= ZSWAP32 q < 2 ^ 64.
Proof. intros q. unfold ZSWAP32. apply wrap64_range. Qed.


Lemma slice_bytes : forall (a : arr) N ofs n, (forall i, 0 <= i < N -> 0 <= arr_get a i < 256) ->
  0 <= ofs -> 0 <= n -> ofs + n <= N -> Forall (fun b => 0 <= b < 256) (arr_slice a ofs n).
Proof.
  intros a N ofs n Ha Ho Hn Hle. apply bytes_ok_slice_at; [exact Ho|]. intros i Hi. apply Ha. lia.
Qed.





Lemma scan_zero_loop : forall k inp next have cl,
  0 <= fst cl < have -> have < 2 ^ 32 ->
  0 <= fst (loopZ (Z.of_nat k) (fun cl : Z * Z => let '(copy, _) := cl in
         let len := arr_get inp (next + copy) in
         let copy := wrap32 (copy + 1) in
         (negb (len =? 0) && (copy <? have), (copy, len))) cl) <= have.
Proof.
  induction k as [|k IH]; intros inp next have [copy len] Hc Hh; cbn [fst] in Hc.
  - rewrite loopZ_le0 by lia. cbn. lia.
  - rewrite (loopZ_step (Z.of_nat (S k))) by lia. replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia.
    cbv beta iota zeta. rewrite (wrap32_id (copy + 1)) by lia.
    destruct (negb (arr_get inp (next + copy) =? 0) && (copy + 1 <? have)) eqn:E.
    + apply andb_prop in E as [_ E]. apply Z.ltb_lt in E. apply IH; cbn; lia.
    + cbn [fst]. lia.
Qed.

Lemma scan_zero_bound : forall inp next have, 0 < have < 2 ^ 32 ->
  0 <= fst (scan_zero inp next have) <= have.
Proof.
  intros inp next have Hh.
  pose proof (scan_zero_loop (Z.to_nat have) inp next have (0, 0) ltac:(cbn; lia) ltac:(lia)) as H.
  rewrite Z2Nat.id in H by lia. exact H.
Qed.


Lemma blit_bytes : forall (dst src : arr) N NI dofs sofs n,
  (forall i, 0 <= i < N -> 0 <= arr_get dst i < 256) -> (forall i, 0 <= i < NI -> 0 <= arr_get src i < 256) ->
  0 <= sofs -> 0 <= n -> sofs + n <= NI ->
  forall i, 0 <= i < N -> 0 <= arr_get (arr_blit dst dofs src sofs n) i < 256.
Proof.
  intros dst src N NI dofs sofs n Hd Hs Ho Hn Hle i Hi. rewrite arr_get_blit.
  destruct ((dofs <=? i) && (i <? dofs + Z.max 0 n) && arr_inb dst i) eqn:E; [| apply Hd; exact Hi].
  apply andb_prop in E as [E _]. apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
  apply Hs. lia.
Qed.

Lemma land_mask_range : forall x n, 0 <= n -> 0 <= Z.land x (Z.ones n) <= Z.ones n.
Proof.
  intros x n Hn. rewrite Z.land_ones by lia. unfold Z.ones. rewrite Z.shiftl_1_l.
  pose proof (Z.mod_pos_bound x (2 ^ n) ltac:(apply Z.pow_pos_nonneg; lia)). lia.
Qed.
Lemma land_65535_range : forall x, 0 <= Z.land x 65535 <= 65535.
Proof. intros x. change 65535 with (Z.ones 16). apply land_mask_range. lia. Qed.







Definition obytes (N : Z) (ob : arr) : Prop := forall i, 0 <= i < N -> 0 <= arr_get ob i < 256.

Lemma obytes_set : forall N ob i v, obytes N ob -> 0 <= v < 256 -> obytes N (arr_set ob i v).
Proof.
  intros N ob i v H Hv j Hj. rewrite arr_get_set. destruct (_ && _); [exact Hv | apply H; exact Hj].
Qed.

Definition mc_step (win : arr) (st : arr * Z * fromptr * Z) : bool * (arr * Z * fromptr * Z) :=
  let '(ob, put, from, copy) := st in
  let v := match from with FWin i => arr_get win i | FOut i => arr_get ob i end in
  let ob := arr_set ob put v in
  let copy := wrap32 (copy - 1) in
  (negb (copy =? 0), (ob, put + 1, from_succ from, copy)).

Lemma match_copy_mc : forall win st, match_copy win st = loopZ (snd st) (mc_step win) st.
Proof. intros win st. reflexivity. Qed.

Definition from_fits (from : fromptr) (c put W : Z) : Prop :=
  match from with FWin i => 0 <= i /\ i + c <= W | FOut i => 0 <= i <= put end.

Lemma mc_loop_spec : forall n win ob put from c N W ob' put' fr' c',
  Z.of_nat n = c -> 1 <= c < 2 ^ 32 -> 0 <= put -> put + c <= N -> obytes N ob ->
  (forall i, 0 <= i < W -> 0 <= arr_get win i < 256) -> from_fits from c put W ->
  loopZ c (mc_step win) (ob, put, from, c) = (ob', put', fr', c') ->
  put' = put + c /\ arr_len ob' = arr_len ob /\ obytes N ob'.
Proof.
  induction n as [|n IH]; intros win ob put from c N W ob' put' fr' c' Hn Hc Hp HN HB HW HF E; [lia|].
  rewrite loopZ_step in E by lia. unfold mc_step at 1 in E.
  set (v := match from with FWin i => arr_get win i | FOut i => arr_get ob i end) in E.
  assert (Hv : 0 <= v < 256).
  { subst v. destruct from as [i|i]; cbn in HF; [apply HW; lia | apply HB; lia]. }
  rewrite (wrap32_id (c - 1)) in E by lia.
  destruct (Z.eqb_spec (c - 1) 0) as [E0|NE]; cbn [negb] in E.
  - injection E; intros _ _ <- <-. split; [lia|]. split; [apply arr_len_set | apply obytes_set; assumption].
  - replace (Z.of_nat (S n)) with (Z.of_nat n + 1) in Hn by lia.
    assert (HF' : from_fits (from_succ from) (c - 1) (put + 1) W) by (destruct from as [i|i]; cbn in HF |- *; lia).
    pose proof (IH win (arr_set ob put v) (put + 1) (from_succ from) (c - 1) N W ob' put' fr' c'
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (obytes_set _ _ _ _ HB Hv) HW HF' E) as (A & B & C).
    split; [lia|]. split; [rewrite B; apply arr_len_set | exact C].
Qed.

Lemma match_copy_spec : forall win ob put from c N W ob' put' fr' c',
  1 <= c < 2 ^ 32 -> 0 <= put -> put + c <= N -> obytes N ob ->
  (forall i, 0 <= i < W -> 0 <= arr_get win i < 256) -> from_fits from c put W ->
  match_copy win (ob, put, from, c) = (ob', put', fr', c') ->
  put' = put + c /\ arr_len ob' = arr_len ob /\ obytes N ob'.
Proof.
  intros win ob put from c N W ob' put' fr' c' Hc Hp HN HB HW HF E. rewrite match_copy_mc in E. cbn [snd] in E.
  eapply (mc_loop_spec (Z.to_nat c)); try eassumption. lia.
Qed.






Definition bkv (iv : ivariant) (n bk : Z) : Z := if iv_aux iv then swrap32 (bk + n) else bk.
Definition sbv (iv : ivariant) (v bk : Z) : Z := if iv_aux iv then v else bk.

Lemma add_back_eq : forall iv n s c r,
  add_back iv n (mkW s c r) = ARun tt (mkW (iset_back s (bkv iv n (is_back s))) c r).
Proof. intros iv n s c r. unfold add_back, aux, bkv. destruct (iv_aux iv); [reflexivity | destruct s; reflexivity]. Qed.
Lemma set_back_eq : forall iv v s c r,
  set_back iv v (mkW s c r) = ARun tt (mkW (iset_back s (sbv iv v (is_back s))) c r).
Proof. intros iv v s c r. unfold set_back, aux, sbv. destruct (iv_aux iv); [reflexivity | destruct s; reflexivity]. Qed.
Lemma bkv_range : forall iv n bk, - 2 ^ 31 <= bk < 2 ^ 31 -> - 2 ^ 31 <= bkv iv n bk < 2 ^ 31.
Proof. intros iv n bk H. unfold bkv. destruct (iv_aux iv); [apply swrap32_range | exact H]. Qed.
Lemma sbv_range : forall iv v bk, - 2 ^ 31 <= v < 2 ^ 31 -> - 2 ^ 31 <= bk < 2 ^ 31 -> - 2 ^ 31 <= sbv iv v bk < 2 ^ 31.
Proof. intros iv v bk Hv H. unfold sbv. destruct (iv_aux iv); [exact Hv | exact H]. Qed.
