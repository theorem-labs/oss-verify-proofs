(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/InflateInvRun.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 332 lines of code are new or changed and 7 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.zspec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.zspec.zmodel Require Import ZChecksum.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.zspec.zmodel Require Import InflateInv.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.zspec.zmodel Require InflAdlerExact.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_InflateInvRun () := KReplay.lz_vm "##k:I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit5zspec6zmodel<InflateState=i!s3%_state00!t:~e5icall!t2~!t2$regs00C!t2q:!t2&Inv4RINVC56Stdlib6ZArith6BinInt1Z2lt!sB<3addC!ur~7ir_bitsK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI3I!sK+4Init5Logic2eq00I!tP?!wbs6ZIface7arr_len!w$~e8ic_input!uq83and00!y1>e!w`@1!v6~ge!zU=8eqb_spec!zZ~!zZ$have!vW29Datatypes7reflect!v_>3eqb!sf<4boo!#3b~ate4ares!{C/!tQ3unit00K!tQ~!tQ%2!t1~e2iw01!u:~!u:&1K!veA1!zL~e6wset_rK!#:#~!#:#$1!|c~!|c$next!#3?x6wrap32!}E=sub!wk~e6ir_put!v_~!v_$lef!v_~p64!#6U~7ir_hold!u7y5shl!u6~!|4%_in!y\~!y\$o!y\~!t1&re!#>R82ex!#:3~!#7U$!#B0r=!t/&InvRun5same5!t1~un5tcons!#3p<mul!sC=pow!wA85False00K!#C2;1K!#F@:1C!s[8no!#A}<>pow_pos_nonneg!ta84True!#@p=:pow!sf&!#;e<list02I4!sj&9micromega:ZM!s1';!t#%!wn$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@!wV7!sD,!t$75Tauto8GFormula08I!voC7!sQ'0C!su;5eKind!t<<4ki!{]%!t\D7!sJF4K!u$L!tA77EnvRing5PExpr!#Q&H1!tAD3Op2!t=G!yC=6option!{q8!sk23!t]I3!vkF5!sqI5!xi<8B!sq&!sH6!|@-CZ!sT$Checker_soundK!#Mk@1!sxA=!sx0!sR6!{n&4find!#9=~n8pull_acc!#7~9x!#7~98eq_ind_r!x`E!{ZE!#5M%4!sr>3Pol!z?/!#Uc5!#3t@!}xG3!uCE5!#Dex9!#JW$_id!tQE7!u|>N02!#C=~3w_r!t-~e3w_!#YIr;!t-&Arms8PULLBYTE!u:~e:irset_bits!t5~!t5'hold!#AR;6shiftr!#3G~n8drop_acc".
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
    ltac2:(KReplay.run1z (kr_t_InflateInvRun ()) [] "#'r?p%1p%2p%3p%4p%5p%6p'2g0000g001\g003@S10g004dS11p,2NIp,2NOf0O3S12g006CS13g006_S14g007<S15f1O1g008`S16g009>S17Q!s%$g009cS18O1O1S19O1S1:O1S1;O2Q16Q!sM'Q1:!sH%<O1S1=O1S1>O2g00:HS1?g00:bS1@g00;@Q!s-$<^S1Af3O1O2!tt$O3!s>%>CS1Bg00>^S1Cg00?:S1Df0O2S1EQ13f0!sT%2O2Q1BQ1CQ1Dg00?XS1FQ1@Q1Af6O1f1O3S1GO2Q13Q1G!tw-=O1!tv%HO2O2pB1000i201ipB1120g00A6g00AXS1If4O1Q1D!u=$C<S1JQ1?!t2$!s@+3g00C_S1K!s:-!th$!s7$5!se,D<S1LQ!sh/6!sh,D\S1Mg00F?S1Np-0Q1LQ1MQ1NO1f1g00F_S1OQ1Ng00HBS1Pf:f9f8O3S1Q!t'$IcS1R!sF%KFS1Sg00KfS1TQ1Qg00MIS1UQ!xY$NmS1Vf8O1!v/$8O1!se$PQS1Wg00QnS1XQ1I!sG1!y-$RKS1Yf8!s2$SnS1Z!s2&URS1[!t&%VoS1\!s=&XSS1]Q!wW+9O1Q!tF%O3Q15!s/$2O2O1Q1WQ14!s9&Q1;!t<&YoS1^!sq&[QS1_!s2&]4S1`!sd$9O2O3n010!s#$20001g00^WS1aQ10!s%$BQ!z5$_1S1bf1Q1Pf=f<f0O3O3!sC$2Q!y}$`RS1cf;f0O!s7&b5S1d!s7+!wv'5f0O1!tz&;!tz'3!sG-I!sG%!v^$;!v^0!sL/V!sm+V!sL83Q1D!sh&O2!s['\!s[+\f;!v#$cXS1e!v~,<!v~%;O1!ye$d5S1f!{Y'!}n&g!u/&O2S1h!wC$3!s+$!s$-i212r'pB0121!ur,bf0Q1Pf;f:f9!vZ%!uf'9!{#&!yZ$dRS1ii221xi231ai242w'i252rci261wn1011220003211231241012420125126f1!t#,7!t#&S1jg00doS1k!tY%Q1QQ1Q!tR/8!|S,eJS1l!sK%O2f0O4i271E!uE$7f0!vU$edQ1jO1!#3>'!zS'!#3P+!sz&!xi04!sM&!sB+!#4]'!s[+Y!sm4Z!sm7!sM$!sB+p,2NO!y40!{Z$!t+/!su%!sV$Q!{l%O2!s9$_!sP'O!#5_-X!s?&!tM-!th/!tk+!}8&!z,$!}1&>!#6O/Q!~$%!sI&!s2$Q1fQ!y\%!}t'!s$6Q!}51!wT$TQ1Pf<f;f:O3Q1U!vn&:!{c/S1m!~h$!|K$!s@2nO1Q1Y!s<%Z!s,%[!{r&!s3$!#3m,!|_$!t%$O3S1oQ15!s2$2!#3p0!s\$;O2S1pO1Q1^!s7%_!s,%`!sX$9O2!u''!#360Q1cf:!~x+d!s2-!#3+/p!~x7n!~g7m!~V2!t~$!~V7!tl$eQ1o!wN,!uR'!~%6!}{'f7!{O,:!z`2!#3k'!{O1!vc$!sB&!{O7;!sm2Z!sm7!sM$!sB+!{O7;!{O9!s]$_!sy'C!s2&!{O9!t1/!th1!{O-;!{++!#7^%!{O5!sI,!s2$Q!#5v%!s$4!vZ0<!vZ7<!vZ%<!vZ;<!vZ4!sm6!sM$!sB+!vZ7<!vZ9!s]$_!sy'C!s2&!vZ9!t1/!th1!vZ-<!vZ-<!vZ9!sI,!s2$!z[,!s?$!vd9!#3%9@f?f>!#3%->O!~g0q!#3%+!s@2rO1Q1Y!s<%Z!s,%!#3%&!s3$!#3%,?O1!t%&O3S1sQ15!s2$2!#3%0!s\$;O2S1tO1Q1^!s7%_!s,%`!sX$!#3%%@f?!#3%5>!#3%,>!#3%8t!#3%6r!#3%6q!#3%1!t~$!#3%6!tl$eQ1s!wL,!uR'!#3%>0!{;,>!{;7!vQ$If?!{;;?!{;4?!{;7!sm$Z!sm,!{;3?!{;9!s]$_!sy'C!s2&!{;9!t1/!th1!{;-?!{;-!sW$!{;5!sI,!s2$!vm,?!{;=!vR1@!vR%@!vR;@!vR4@!vR7!sm$Z!sm,!vR3@!vR9!s]$_!sy'C!s2&!vR9!t1/!th1!vR-@!vR-@!vR9!sI,!s2$!vR,@!vR9!~e<DfCfB!~e/BO!~K0u!~e,!s@2vO!~e$!s<$Z!s,%!~e'!s3$!~e-CO1!t%&O3S1wQ15!s2$2!~e1!s\$!~e$xO!~e$!s7$_!s,%`!sX$!~e&DfC!~e6B!~e-B!~e9x!~e7v!~e7u!~e2!t~$!~e7!tl$eQ1w!wJ,!uR'!~eB!{#-!sk$!t3&!{#7C!{#4C!{#7!w-$!sB&!{#7C!{#9!s]$_!sy'C!s2&!{#9!t1/!th1!{#-C!{#-!sW$!{#5!sI,!s2$!v[,C!{#;!v,-D!v,4D!v,7D!tz%D!v,;D!v,9!s]$_!sy'C!s2&!v,9!t1/!th1!v,-D!v,-D!v,9!sI,!s2$!v,,D!v,7!~+<HfGfF!~+/FO!}j0y!~+,!s@2zO!~+$!s<$Z!s,%!~+'!s3$!~+-GO1!t%&O3S1{Q15!s2$2!~+1!s\$!~+$|O!~+$!s7$_!s,%`!sX$!~+&HfG!~+6F!~+-F!~+9|!~+7z!~+7y!~+2!t~$!~+7!tl$eQ1{!wH,!uR'!#=kGY!t%'!zZ-G!zZ7!vc$!sB&!zZ7G!zZ9!s]$_!sy'C!s2&!zZ9!t1/!tA&!zZ5G!zZ-!sW$!zZ5!sI,!s2$!v8,G!zZ9!uq-H!uq7H!tf%H!uq;H!uq9!s]$_!sy'C!s2&!uq9!t1/!tA&!uq5H!uq-H!uq9!sI,!s2$!uq,H!uq5!}K<LfKfJ!}K/JO!}10}!}K,!s@2~O!}K$!s<$Z!s,%!}K'!s3$!}K-KO1!t%&O3S20Q15!s2$2!}K1!s\$;O2S21O!}K$!s7$_!s,%`!sX$!}K&LfK!}K6J!}K-J!}K821!}K7~!}K7}!}K2!t~$!}K7!tl$eQ20!wF,!uR'!}KHZ!t%'!zF1!vQ$ZfK!zF;K!zF9!s]$_!s]%!zF&K!zF;!t1/!tA&!zF5K!zF-!sW$!zF5!sI,!s2$!u~,K!zF7!u]1L!tR%L!u];L!u]9!s]$_!s]%!u]&L!u];!t1/!tA&!u]5L!u]-L!u]9!sI,!s2$!u],L!u]3!|{<PfOfN!|{/NO!|a/22!|{,!s@23O!|{$!s<$Z!s,%!|{'!s3$!|{-OO1!t%&O3S2!|h$NO!|{4!s\$!|{$5O!|{$!s7$_!s,%`!sX$!|{&PfO!|{6N!|{-N!|{95!|{623!|{62!#ih2!t~$!|{7!tl$eQ24!wD,!uR'!#FNJ!vc/!z29O!z29!vv$_fO!z2-O!z2;!sR$Z!sR'Y!s/'!z21O!z2-!sW$!z25!sI,!s2$!ul,O!z25!u8-P!u89P!u8%P!u8-P!u8;!sR$Z!sR'Y!s/'!u81P!u8-P!u89!sI,!s2$!u8,P!u81!|B<TfSfR!|B/RO!|$06!|B,!s@27O!|B$!s<$Z!s,%!|B'!s3$!|B-SO1!t%&O3S28Q15!s2$2!|B1!s\$!|B$9O!|B$!s7$_!s,%`!sX$!|B&TfS!|B6R!|B-R!|B99!|B77!|B76!|B2!t~$!|B7!tl$eQ28!wB,!uR'!|BH!u]$!ye7!vS$_fS!ye-S!ye;!sR$Z!sR'Y!s/'!ye1S!ye-!sW$!ye5!sI,!s2$!uI,S!ye3!tw-T!tw%T!tw-T!tw;!sR$Z!sR'Y!s/'!tw1T!tw-T!tw9!sI,!s2$!tw,T!tw/!{\<XfWfV!{\/VO!{B0:!{\,!s@2;O!{\$!s<$Z!s,%!{\'!s3$!{\-WO1!t%&O3S2<Q15!s2$!{\2!s\$!{\$=O!{\$!s7$_!s,%`!sX$!{\&XfW!{\6V!{\-V!{\9=!{\7;!{\7:!{\2!t~$!{\7!tl$eQ2<!w@,!uR'!{\B!yL'!u],!yL+V!yL;!vh$ZfW!yL'W!yL7W!yL-!sW$!yL5!sI,!s2$!u2,W!yL1!tI-X!tI%X!tI'X!tI7X!tI-X!tI9!sI,!s2$!tI,X!tI,!zm<\f[fZ!zm/ZO!zS0>!zm,!s@2?O!zm$!s<$Z!s,%!zm'!s3$!zm-[O1!t%&O3S2!yT$Z!zm5!s\$!zm$AO!zm$!s7$_!s,%`!sX$!zm&\f[!zm6Z!zm-Z!zm9A!zm7?!zm7>!zm2Z!zm;!tl$eQ2@!w>,ZO!#JdJX!uV+Z!t0'Y!s/'!xv1[!xv-!vm$!xv5!sI,!s2$!t^,[!xv/!s}1\!s}-\!s}9!sI,!s2$!s},\!s}'!ys<`f_f^!ys/^O!yY0B!ys,!s@2CO!ys$!s<$Z!s,%!ys'!s3$!ys-_O1!t%&O3S2!uL$^!ys5!s\$!ys$EO!ys$!s7$_!s,%`!sX$!ys&`f_!ys6^!ys-^!ys9E!ys7C!ys7B!ys2^!ys;!tl$eQ2D!w<,^O!#5bM!v+,!xR&^!xR9_!xR-_!xR/_!t<'f\Q1Vf`O1g00f=S2F!sG&`!s`+DQ1gO2S2G!tH,a!sC/!sy'b!xP%H!$<e&!s+%!s['!si$Ig00feS2Jg00gAS2K!sa&c!$=i$pB0000i282Ha!uj$8Q2IQ2J!sj'f!sU,O2S2L!t8-!sR$!u2%6Q1<O1S2MO2S2NQ!u-+2M!u&2!sH%O!t~1S2P!tC&!tl%2M!th,!tb%S2Q!te0!sh0!sF$R!wJ0d!wJ-d!wJ/!s?$S2S!wz0Vfe!sV+!s2$!#Cn$2O2f4!sz,f!sz-g!sz/g!sz%T!sz05fh!yA-h!yA&!tC0i!tC-i!tC/9!sk,j!t&%U!sn&k!sn&p,4NO3!su,!#<~%S2VQ13!s3$!vA$S2WO2S2XQ1BQ2VQ2W!tN0n!tN-n!tN/0!sS%p,4NI!t32IO2S2Y!t3&I!t3&ZO2S2[!t3$YQ2Z!t30s!t3-s!t32!sS$2GfFf0f<!}%&3!yS$!{L1w!u{%\!xb$123!~9$!$Fr%geS2]g00hES2^g00i1S2_g00i]S2`!sI%jFS2a!s1&oS2bQ!s%'g00kNS2cO1O1S2dO1S2eO1S2fO2Q!sc$Q!s^$Q2eO2S2g!s4'cO2S2hO3O3g00kmS2iO2g00lYS2jQ2^!$>q%m9S2k!s5$g00mYS2l!tQ%n7S2mQ1@f2O2S2nf1Q!s5%3O2S2oO4S2pg00nUS2qQ1@!sd$o3S2rg00oWS2s!s;&10BS2tQ1NQ1Ng010aS2ug011AS2vQ!sL&Q!sG'Q!sB%eS2w!sB:2IS2x!to$134S2y!s1&WS2z!#9>'{g014<S2|g014cS2}!wK$DO2S2~O4Q1SO7O6g015FS30Q1NO1Q2r!t>7Q!tU9Q!tP'5hS31!w1$y!t1$8O2S32Q2{O3Q2|!s<'!$Bh%2S33!tL&Q!tE^Q2~g016KS34Q2{!swiQ34Q32!sr&S35!su'g0172S36!sc835!s}A32g017VS37Q!uo+O7O8!s$%g018=!sd,uO2S3!s;$_f0f2Q1lQ1Lg019QS39O!#;m$Lg01:1f0f2O2Q39O3dg01:]!xK%f1O3O4S3:i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!~2$<i2=4__x!~@%=i2>4__x3!s4$>!~'+!#=J$f2Q1DO3Q1i!#8j%3;!#=c&4f1f3O2f2O3!#3f$f4O2S3<!s3&3!#6]$3<Q13f4f5O2!#9\0!s+212<!s+$=!s+$>f0Q1Ifx!#4P%Q1VfxO1fpfefifmO7i2?7__arith!uW$?i2@7__sat36!s7$@i2A2H6!uJ$Ai2B2H5!s2$Bf1f0O2n20!$Mq&12!s/&!s^$3i2C2H4!sR$Ci2D2H!v6%D!s^EE2H!vp%Ei2F2H!w2%F!s^=i2G2H!#<?$Gi2H1H!s1$H!sW?I!uZ&3!tB$Ii2J!s7&4!s7$Ji2K!s7&5!s7$K!v&%!#;//!#E2&a!#E2$`O1O3S3=!#8d$3=Q!$V5$g01;<Q1\!sM%5!s,%!sa'b!sa%a!sa%>!#?\&!#AK%S3?Q!#A`-b!#9i'DQ!#@?/!ye$@!#?Q/!#>Q$!#?U33A!#?U0S!#?U13BQ2NQ2PQ2QQ!#?a/!u$'f!u$%e!u$%CO2S3D!uf$C!uf$S3E!t~,fO1!#?P-!si'h!si%g!si%FO2S3!#;`$!sG'i!sG%hO1O3!s|&H!#A</i!v<%I!#@C%i!#@C-!sB&JO2S3KQ2U!#?[+\fk!sB%L!s^&l!s^/l!sB%MO2S3N!#@~/m!s@%O!#@9%m!#@9%S3P!sJ,n!ua$>!s7,o!s[%Q!s[&p!s[+R!#@q&!#@L/!s]'s!sn$!#@61!#?i/!sP'x!t/%S!#?V-J!#?V-S3T!#?Y5|O1!#3F%!sI$UQ1@Q!#=t%Q!#=m%!#=N%!t,$VQ!#=D%!#8x:!#8K+Q35O8Q38Q3:!#6J$!#6>$!#65$!#6,$S3W!xQ$!y:&!t1%X!#4h-S3Yf0Q15f}O1f=O2!#4B$!#47&L2H8!sp$Li2M2H7!s2$M!#3WB!#4i$!#4cH!#4]$!#4WD012E!#4EB!#4?$!#4:B!#4/$!#3|$!#3q-Q3?Q3@Q3AQ!}J53DQ!|v&4!|v&!#Qm$3Z!y{$f4Q3GQ!|B%3IQ3K!sQ,j!sQ+[!sQ%9Q3LQ!{W%3OQ!{9&4!{9&!sQ$!sN%>Q3QQ!z{=4!z{&!sX-!{'B4!{'&!sX1!sE$3TQ!zW9!zME!#?H@1!#?N$Q!#Ch%!u~$\O3S3]Q37!s<'!}\$^!#@k'_!#Ab+!t&@]Q34Q!s^+!{pC!t8$3Q14f0!tV&`!tH&a!v<%f!wn'b!#M-$!|2-!|/,{!|/1!|%%!{{~!{{~!{{I!sX$7Q!#Xz+!#[6&aO1Q1]Q3>Q!#<'&!#Zx$!sC,e!sC$f!#<N-O2O2S3c!#Y^%CQ1DQ3c!#=U%c!sR'4!sU&!wU$O!#^`-!tP1bO!#\`0c!#:c$b!#;+$dQ!#=V&!tf-b!tf&dQ2H!tZ%e!tZ0e!tZ&e!tZ0b!tZ0!#_=;ffefd!#_=-dO!#^{-3f!#_=+!s@2gO1Q1Y!s<%Z!s,%!u['d!u[2e!u[%d!u[%hQ!#W/&O2O1S3i!#_@+d!u'&S3jO1Q1^!s7%_!s,%`!s[$!#_@%ffe!#_@5d!#_@,d!#_@73j!#_@53g!#_@53f!#_@1!#YK%!#_@4d!wg&hQ2S!wg%k!#vQE3iQ3k!x7/!ss%e!ss&C!zD,e!zD,l!xZ&l!xZ0e!xZ0g01<b!x\9ifhfg!x\/g!xB1!$dc,!s@2nO1S3oQ1Y!s?%Z!s,%!x_'!s3$]Q3FQ!#[V&!#d`0g!xF+pO1S3qQ1^!s:%_!s,%`!s[$!xI&ifh!xI6g!xI-g!xI9!$dS63!$dS63!$dS2!#]Y$3r!xL7g!wW&FQ2T!wK%s!xL;!vv,f!v\1t!vv,!s@2uO1S3vQ1Y!s?%Z!s,%!vv'!s3$!|W-!tZ$!t+$O3S3wQ!#Gd&!|W%xQ1WQ3ZO1S3yQ1^!sd%_!s,%`!sO$9S3zQ!$ob+!y&$hfgffO3Q3z!wE%hfgQ3zO3S3{!vD&!#Oz$!#_=$3!$ES&cff!sY&!wY$!s3-!wZ&Q3zO1Q3Z!w[1!s<&u!w\1!s<&t!w]2!uR$S3|!w]+!sN%!v:-eQ3!$QL,f!|7,}!wj3S3~Q!$r+$3{!|2$=<S40!}?$!#=g$!u_21UQ3mQ!{Y3f0Q!z|<S4!$>W&cfgQ41!zm,!s3,!~X%q!zj$S4!s:/o!zi23m!ze$S4!s:$!zY'f0Q!z=5i2N1z!z@$NQ!uI&u!uI<f0!}{23s!uI?4!uI/4!uI/!s3&!u;-f0!u:+!u+1!t2$!u,&S45O!|E1!u'+Z!wN>n!u+4f0!u'<6!u'/6!u'/6O!t}1!#39/3n!u6%!tp61k!td5t!w,$!}o03}!u<$!}1947O3S48!th&fQ47O2S49!tk&!s6':!t^-Z!|M$S4;!s:-u!|K$S4<!s:-t!|I$S4=!w;$!|='3}Q3}O3S4>O2S4?O2S4@O2S4AO2S4BO2S4CO2!uP$!#?-$t!v:&!s4%uO2S4D!t3,14!uh%!$Z\'S4E!sU,!u}%O2S4F!s;-Z!s;'G!sn0!vR0!$<+'S4H!sL-!va$!t8+I!s@$!s~%Z!v{-O2S4!#WK$_!sV'OO2S4KO2S4L!sX'X!wQ+!t@&!t}-M!t$-DQ3ZO2S4NQ13Q!#M;%S4!sw$P!sJ-}O2S4Q!sJ$}!#4&%3Z!{A%RO2S4SO2S4TO2S4UO2S4VO2S4WO2S4XO2S4YO2S4!t5$[O2!#Zh+!t]&\!#Zh/gO!#uJ5hO!#TI&!#Zt+4]!#Zt2i!#Zt54^!#Zt/3J!#Zt14_!#PP/!tj%3[O2S4`!tf-4Q!#q@&;O2!tn3!sC$l!sC+S4a!ty3b!ty1!sW$m!sW&S4c!u+5d!#w854cO2S4e!u73f!z;-4!#ZZ'!%-V,!t7$VflO1O3Q3M!tq%gO2S4hQ13Q4gQ4aO2S4i!sl-V!s\%!#=J'4jO2f6!t50n!t52o!t5%n!#]1$!x$'n!#:=&O2S4k!#O?$Q1\!sT%!sd-p!sd%o!sd1o!sd'!w10o!w1+O2S4l!uv-!st'q!st%pO1O3S4mO2S4n!ub$m!#^s$4o!ub0q!ub1pO2f?!sy3s!sy%rO1O3O2S4qQ!#_~-t!sD%s!#_~+4r!tf-\ft!t%%s!s\$!s5$!u\,!sB$O2S4t!td0u!td1uO2fD!sw,v!s<%v!sw&wO1Q2\O2S4wQ1BQ3S!s>$!#VE%!~2$x!t'0y!t'1yO2fI!};,z!s<%z!sk&{!sk+{!#`1=!s~$~!s~1|!#`AG4Q1Vp+01D!sc1}!#y%0P!#`Q/4~!#`Q4p+01HO!#`T-50Q!#X{W!#`J,!#rOF!#Y41!u9+51O3S52!#XHN!#gK'4f!v'-!#X54!vO$IO1f}!#X8&i2O!#k_%8!s7$Oi2P3H1!#3Z$Pi2Q2H9!s2$Q!#W|G!#X|q!#Xv~!#XvNi2R!vD&7!s7$R!vJ%Q1kQ4DQ4[Q4\Q4]Q4^Q!#8i14`Q4bQ4dQ!#6p$4hQ!#60+XQ1I!#60153O2S54f6Q4kQ!#4S$4nQ!#4#+!sY$!#4#055O2S56f?Q4qQ!#3F$4sQ!~t,!sY$!~t157O2S58fDQ4vQ!~Y+!~J,!sY$!~J159O2S5:fIQ4zQ!~/@!sc$!~/15;O2S5<!~2FXQ1I!~255=O2S5>!~5+4~Q!}Y[!$%&8!#|7BQ2|Q!$$I,S5?!#~/B!~iPg01=ZS5@!t;&!~^%A!#d`&5BO8!~cH!#Hy%!#{\05CQ3X!v}+f2!~|8!#3&/I!#3&%p+01AfyO3S5D!#32$!{[%!~x%!~r~!~r~!~ro!~g4EQ4Z!~gR!#I_&4jQ53!#JO'!~]6!sO+pQ55!sO,!~S5!sO+uQ57!sO,!~I5!sO+yQ59!sO,!~??!sY+|Q5;!sY,!~5?!sY+}Q5=!sY0!~$1!s%+2]Q2^Q2_!$5n$g01>=!s-&f!s-%?G!z~&!$5|&dO2O3Q2hO3Q2iO2!~s'O3S5E!#w%+l!sR$nf!s1+!s+%mQ1@f4O2S5Ff4g01?eS5G!}c$O4S5Hf3Q!s5+O4S5I!#3fw3!#3f1!$2le!$4i$2zQ19!~J$!#3R&J!t&`!#@A'33!$5x%!$4o&S5K!$4rf!$3n&S5L!#s,I!t`$52Q!#6<%3!#6<%M!tn2!$4e&!#6E@!s+$=!s+$>i2S4__x!$0?$SQ!zb/!#6h$1!#6h2NQ3<!{X+f2f3O2f4O3S5O!s?/Q14f4!#7++Q1Xf5!#7;-f6O3!#7?1!#7K1!$3T-!s+$Sf0!#FF%I!$3]'!#7l&!#Cz+!#7v$=fufyO8!#7w~!#7w~!#7w~!#7w3FQ4Y!#C`WY!$-b$!#CM;Yfq!sF$!#C::Yfu!sF$!#C#:Yfy!sF$!#BlDYf~O!$/$HY!#BV%!#MU,!#7D$3WQ!$+s$Y!#J[&q!#{m/!yV~!yV~!yV~!yV+GQ4X!yVXZ!yVBZ!yVBZ!yVBZ!yVLZ!yVLZ!yVDZ!yV'm!yV~!yV~!yV~!yV9HQ4W!#E#Y!#41$!y`+!#g`%!#E/=!#4B$!yq+!sW'!#E7<!#4S$!z&+!sW'!#E?<!#4d$!z;+!sW'!#EGF!#4u$!zL+!sa'!#EOF!#5-'!z`/!sg-!#E]91@Q!#DlJ5O2S5Pf4!#DX+!#Dd0!#Dav!#Ce+!%m=&O2S5Q!#Q^3R!#BsB!#D?D!#C_g5Q!#C_'S!su+5K!#BtT!s+$Si2T4__x!$Lg$T!x#3!#B}$3!#B}0!#4U$!ws%TQ5O!s6&6O2S5U!#C<+4f5!#BaX!s+$T!#Bg-!#SP,!#u`$!#5V&!#<8+!#Bq&ifyO9!#5i~!#5i~!#5i~!#5i3IQ4V!#5iW^fm!#u}'!#5];^fq!sK,!#5Q:^fu!sK,!#5E:^fy!sK,!#59D^f~!sU,!#5,D^!#4x%!#SUD!#4s4!s+%of2!#4^,!sC'5H!#4u-!#4i~19O2S5V!#RWQ!#Qub2Q2|!#Ps-W!#51fV!su&!#5-+W!#5-Z!x%03;!#PE'f2f3O3Q5T!s5&4f5!#P3`!#4J0I!yh&!#4@,e!#P3~!#P3~!#P3~!#P37LQ4U!s/$JQ4K!#IdTZ!#C-$_!#Ih>Z!#By$_!#Il>Z!#Bl$_!#Ip>Z!#B_$_!#ItHZ!#BR$_!#IxH!#B;&Q1_!#J#9p-!#4I&!$X-3!#B=+!#_c,X!#vmC6!~aX!#\V0Yg01@C!sX7f4O6S5Z!~7/Y!~1Ii2U4__p!$dV$U!un,1BQ1Cf0f1O2S5[f2O2Q1Cf1f2O2S5\!}t:Uf!#@J$_!#?3-O2!s7,!#Mo,aO4!}j~!}j~!}j~!}j3!}XT_!#>x&O!}V;_!#>u&O!}T;_!#>r&O!}R;_!#>o&O!}PE_!#>l&O!}NE_!#>i,O!}IM!}4\5ZQ5Y!|BV!|:5f2Q5[O2Q!|$D!#G~+!{y'!#OH%!s7,!|$~!|$~!|$~!|$6O4Q1kQ4MQ4T!|3UX!|6&!#Vp'!#d3AX!|D&!#Vo'!#dCAX!|R&!#Vn'!#dSAX!|`&!#Vm'!#dcKX!|n&!#Vl'!#dsKX!||,!#Vk-!#e1=!#Cr'!#;X3p!$e/_!$#1'33O3Q!%#O-S5]!}Q,]!#ExN!t{,!ub$!#:e$!#:b%Q1X!#:e$f3!$3:0!#E\-!#gi-!}k7f]!#:\~!#:\~!#:\~!#:\11kQ4PQ4S!s/$NQ4!#:nUD!$CZ$5^!#h,;4Q15!}S%;O2S5_O2S5`!#h;;!sT$u!sT+aO2S5b!#hI;!sT$y!sT+!tX$d!#hWE!s^$~!s^+eO2S5ff!$=|G5!}K+!sa$gO2S5hf!$2ke!$=FQ]!}:+i!$='O3b!$<w4!#O/&!$w:1!#Cy~!#Cy~!#Cy~!#CyR3Q4c!$uV$!|-53Q5_!sB%!{t53Q5a!sB%!{b53Q5!sz&!{P?3Q5e!$wRD3Q5g!$wF0!{%_!$vM+3_!zTG3aQ13Q!$u\:p!#VD+G!zW~!zW~!zW~!zW4!#BP%QQ4R!#xuW4Q1\!#BS$!$R2,nO1!$SP%!$R2-mO!$f/&5j!#yO=!sx$q!sx2r!sx%q!sx1q!sx,k!#z%=!sx$u!sx2v!sx%u!sx1u!sx,l!#z[=!sx$y!sx2z!sx%y!sx1y!sx,m!#{5G!t&$~!t&1p+0!|E$!$Pv$!t,/~!t,,n!$Q%J\!#:''!t01EO1!$QF+!t3-!#Di'!t6%o!#Dr<!#YO@!#f_%F!#tJQ!$Q=Lg01@gS5pQ!$:0%{O3O3S5q!#;;'r!#f\C!#t\D!#sC,r!#e9e!w]'f0Q1e!#F@$O2S5sO!$yt%f4!#sK15T!sZ,3Q1e!%CE&S5tO2!#eaP!$6_+!xX-IO1O2S5u!y10JO!$7+,O3S5v!y]&IO1f!sm$AfyO7!#6l~!#6l~!#6l~!#6l-!#>ES5jQ4e!#>E:k!w~&5_O2!#>M:!$~z&5a!sJ$!#>U7m!sJ'c!sJ$!#>]An!sT'eO2!#>eD!&ag&5gO2!#3>?!#3A<!#3<&2Q5P!#s/$o!#3<a5qQ37!#pD+S5w!#q;C!#sl\7Q!%Um&!|f$x!$GOt5x!#r]3w!#4HX!s+$!$$[43Q5s!%PA$?Q1@f5!#4@2U!sI$tf6!#4/N!s+$T!#4564!#s'-!$n5$5uQ!#3y/H!#3y&!#s#~!#s#~!#s#~!#s#/O4!s$7Q!$ki+VQ47O1S5yO!$x`,1I!s<&!%'n04Q5yQ5z!$Rc'!sW-Y!sW&{!sm0Z!s<&|!sm3{Q5|!$4s'!sA-^!sW&}!t0/!su$5|Q1_!sD&~!#[9$5~!#gy%!tB,XQ5~!t%$Q!tX+!t[+5!sd%60O2Q13Q60Q1!%nP3!sI&!$w1%6!zR'60O2!s$;eQ48eQ1kQ49Q4C!%0@&@Q5{!$yq&!uW-5|Q!$z7%3S6!v2-5}!${M%O3S6!sV/~!$zn%O3S64!vD'`!tu$!%#T&3S65O2S66O2S67O!%]P$@!tK'2Q1kQ62Q67!s>'Z!s>-3Q66!s>'^!s>-4Q65!s>'!$|l%!s5'!tC%2!ya,kQ4:Q4B!$[~ZcQ1eQ1;Q53!wS%!$xs+!s=$!$h/$!w1$!$>;>5_!sm'5!sm-q!sm/!#JM&!$>Q>5a!sm'7!sm-u!sm/!#JB&!$>g>5!uK+9!sm-y!sm/!#J7&!$>}H5e!sw';!sw-~!sw/!#J%&!$?;H5g!sw'=!sw,!#J7-;!$i>+!s},!#=S3!#qk>!$Y}E]Q!#H|%\Q5MO!$Z0%!$ZA'!sB+33O3O!%i0+!#:sD!tl&!ud+3`!uJ'X!$sd0!up$f0!sD%f!u`&!#:Q-!#:?0!#GH+!#9n~!#9n~!#9n~!#9n-!wB,6!v|&Q5z!zy-f!zy/f!yz'eQ4:!#6J$;Q4A!#3x%3Z!#4C$4<Q4@!s:'u!s:&=Q4?!s:'t!s:%3|Q4>!#H9S1D!#3q'!#H=7!sF%!#r~:!sF'!#rn:!sF'!#r^D!sP'!#rND!sP&p!#r8<!#_sT!$rup7!%r1+!$r_H!$rI%3Q1Df!$r<7Q!$r#~!$r#~!$r#~!$r#2!{t%}!#=:+!#=@%3yg01AJS68Q3!$rERBQ5^Q!#hg$2OO2!|38BQ5`Q!#ho$!sJ&!|75BQ5b!sJ$a!sJ'!|;5BQ5d!sJ$!t:+!|??BQ5f!sT$e!sT'!|C?BQ5h!sT$g!sT-!|Dc!$7VC7!%`U+!|nN!$-^:i!t?B]Q37g01Bj!uD$!%0i$gO2g01CMQ1<!#Da$9!}O'!}QJ13f!#GW$!}X$!%<$+f2!#u'$6:O!#GZ$:!vw&!}s5!#s</<f=O3!~&~!~&~!~&~!~&2O2O6Q3vQ68Q3u!}hU4!{P$3!}h@6!sJ$5!}h@8!sJ$7!}h@:!sJ$9!}hJ<!sT$;!}hJ>!sT$=!}h<!s%+!$|i0!$|M&!&41$f!#Yy$!sA'g!sJ4c!sE%hO3!#E`$!$|x/!#F`+I!#i$`{Q37Q!}4+!#h=C!#<~C!${Vh3Q32!$yf1!#>GN!ti:L!#4yCB!#`8AA!vL0!${K+!#k>d3f2!yf$Q5N!$QL'!$^}$3O2f5O3Q3<Q5U!#5A,Xf6!%78,6;!#5F%;!#5F8!s+;!$R7C!$R,%!#k4&!#KE+f2p!${F+f}O:!#6<~!#6<~!#6<~!#6<4xf1O6Q3~eO4O4i2V2R!t'%Vi2W2EW!s2$W!t7+1!t-$1!u}3i2X2Hb!s2$Xi2Y3R1!$M1$Yi2Z3R!%DZ%Z!t}21!uK2Hi2[2R!%Dz$[!sRE\2R!&$%$\!tl?!sR%]2R!&$I$]!sRE^2R!&6:$^!sRE_2R!$hq$_!sRE`2R!%,A$`!sREa2R!yq%a!sREb2R!%L'$b!sREc2R!w_%c!sR=i2d2N!zE%df0O1i2e1bi2f1ri2g1ei2h1nn10212e12f01021012g1112!&:/$ei2i2r!y0%i!'cq$!'c}0!'do$g01CkQ1Pf6f5f4O3S6<O1S6=O1S6>Q1DO2Q1OQ1NQ6<O2Q1RQ1NQ1SQ1TQ6<!%m4'Q!sV%?!%0=-WQ1XQ6>!#Wn,1Q1Y!sP$Q1Z!s-&!%m,%!s4&!%m-+g01EKQ6<O1O1Q6?O3Q15!t3&@O2!%qA,6!&$]$O1Q1^!sl&_!s-&`!s-$!'cM6!%y24!'cC$9f8!%q^57f!%q^+!s2,!#70$!'c9-7O!#lx%!#gQ-!'c9-!sG$!v++!sL/!'c9-!sL7!#Su&7!vy%!s[%!%r1-!s[$!$'m,8O1!sr&!$&f-7!#Wh%!&X+=S6A!v3,0Q1Pf7f6f5!v3%!uI'!'k:%3O2S6BQ1i!'bWBe!z=+g01Fk!xF$Q6AQ!scIi2j4Hinp!tq$ji2k3HNI!s3$ki2l3Hb!#4-$li2m2HR!s2$m!s+$fi2n1c!s1$ni2o1s!s1$oo").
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
    ltac2:(KReplay.run1z (kr_t_InflateInvRun ()) [] "#%gGp%1p%2p%3p'2g003@S10g00:bS11g004dS12p,2NIp,2NOf1O3g00>CS1!s-$^S14g00?:S15f1O2S16Q14f1g007<S17f2O1O2O2Q13Q14Q15g00NmS18f3O1!s=1AXS19!s=+g00:HS1:Q!tT$6_S1;Q!s\%Q!sL'!td$O3!sj/RKS1<!sD%S1=!s@/SnS1>!tC-:Q11Q1;Q!sU%Q!sB'!u[$!sz&!tJ&YoS1?f3O1!t>/!t#%!s[$g00[QS1@!t''4Q!s2%!sq%!ur+g00QnS1A!sD&!t@+!tP&!sM&!u#&Q17!s;%g006CS1B!s7&g008`S1Cg009>S1DQ!s%1g009cS1EO1O1S1FO1!s/%G!s,%H!wO3VoS1I!tK'BQ!s2%g00d5S1JQ1C!s{$!ss&K!ta+!s$9!vP/PQS1LQ1AQ17f4O1f3O2S1MO1Q1MO3Q!ye/g01HOS1Ng01J6S1Of4g01K]S1PQ1I!sb'O2Q1MO2O3O2f1!v>'8f5!yW0Q19f6!xL58f6!yH%6!yH7Q1<!s[-!s8%>!sm7!sM$!sB+!y;3Q1?f6!y6+S1Q!y90!s`$@!s|'4!s2&!y42!vL$@!t40!tk1!y/-6!ww+!s2$Q!xG2Q1I!sI-!s2$Q1JQ!x0%6!x0B!vi'7!vi77!vi%7!vi;7!vi4!sm6!sM$!sB+!vi77!|y9!s]$@!sy'4!s2&!vf+S1R!vi0!t4/!tk1!vi-7!vi-7!vi9!sI,!s2$!vi,7!vi;!uC-!{l'8O1f7O2S1SO1Q1S!{l2Q1NQ1Of8Q!{]%!sS&O2Q1S!{]&0!w`,9!w`7:!w`%:!w`;:!w`4:!w`7!sm$>!sm,!w`3:!w`9!s]$@!sy'4!s2&!{H9!t1/!th1!w]-:!w]-:!w]9!sI,!s2$!w],:!w]'S1T!w`>!vU$;!vU%;!vU;;!vU4;!vU7!sm$>!sm,!vU3;!vU9!s]$@!sy'4!s2&!vU9!t1/!th1!vU-;!vU-;!vU9!sI,!s2$!vU,;O!{48!u>-!{2'<O1f;O2S1UO1Q1U!{29<!{2&!sS&O2Q1U!{2,!wI-=!wI%=!wI;>!wI4>!wI7>!v>%>!wI;>!wI9!s]$@!sy'4!s2&!wI9!t1/!th1!wI->!wI->!wI9!sI,!s2$!wI,>!wI>!v,'?!v,4?!v,7?!tz%?!v,;?!v,9!s]$@!sy'4!s2&!v,9!t1/!th1!v,-?!v,-?!v,9!sI,!s2$!v,,?!v,7!u<-!zN'@O1f?O2S1VO1Q1V!zN9@!zN&!sS&O2Q1V!#6Z2<fA!v|4B!v|7B!uq%B!v|;B!v|9!s]$@!sy'4!s2&!v|9!t1/!tA&!v|5B!v|-B!v|9!sI,!s2$!v|,B!v|<!uq'C!uq7C!tf%C!uq;C!uq9!s]$@!sy'4!s2&!uq9!t1/!tA&!uq5C!uq-C!uq9!sI,!s2$!uq,C!uq5!u:-!ym'DO1fCO2S1WO1Q1W!ym9D!ym&!sS&O2Q1W!ym3>fE!vh7F!u]%F!vh;F!vh9!s]$@!s]%!vh&F!vh;!t1/!tA&!vh5F!vh-F!vh9!sI,!s2$!vh,F!vh@!u]$G!tR%G!u];G!u]9!s]$@!s]%!u]&G!u];!t1/!tA&!u]5G!u]-G!u]9!sI,!s2$!u],G!u]3!u8-!yE'HO1fGO2S1XO1Q1X!yE9H!yE&!sS&O2Q1X!#;\5<fI!uI%I!vT;J!vT9J!vT%J!vT-J!vT;!sR$>!sR'<!s/'!vT1J!vT-J!vT9!sI,!s2$!vT,J!vT>?fK!u89K!u8%K!u8-K!u8;!sR$>!sR'<!s/'!u81K!u8-K!u89!sI,!s2$!u8,K!u81!xd6LO1fKO2S1YO1Q1Y!xd9L!xd&!sS&O2Q1Y!xd3?fM!v/9N!v/%N!v/-N!v/;!sR$>!sR'<!s/'!v/1N!v/-N!v/9!sI,!s2$!v/,N!v/6!tw'O!tw%O!tw-O!tw;!sR$>!sR'<!s/'!tw1O!tw-O!tw9!sI,!s2$!tw,O!tw/!w~6PO1fOO2S1ZO1Q1Z!w~9P!w~&!sS&O2Q1Z!w~,!un'Q!un%Q!un-Q!un;R!un%R!un'R!un7R!un-R!un9!sI,!s2$!un,R!un4!tI'S!tI%S!tI'S!tI7S!tI-S!tI9!sI,!s2$!tI,S!tI,!w76TO1fSO2S1[O1Q1[!w79T!w7&!sS&O2Q1[!#<</!u@$U!u@%U!u@'U!u@7V!u@-V!u@9!sI,!s2$!u@,V!u@2!s}-W!s}-W!s}9!sI,!s2$!s},W!s}'!v=6XO1fWO2S1\O1Q1\!v=9X!v=&!sS&O2Q1\!zN3!tt$Y!tt-Y!tt9Z!tt-Z!tt/Z!tt'g01L=Q1If!wx$7f[O1fZfXg00f=S1]!sU&[!sn+5Q1KO2S1^!tV,\!sC/!t/']!t/%pB1000!s+%!sX'!sf$_g00feS1`g00gAS1a!s^&^O1f1O3pB0000i202HapB0120Q1_Q1`!sj'J!sU,!t50!sO$!u+%CQ1GO1S1bO2S1cQ!u$,b!t|3!sH$d!t{1S1e!t@'!ti%b!te,!t_%S1f!tb1d!tV1S1g!wR0_!wR-_!wR/!s?$!x8+`!x8&f4!sa,a!sa-b!sa/b!sa'!y,-c!y,-c!ss&!s5&d!t&'9!sU,e!sU-f!sF&p,4NO3!s},!#5=%S1hQ1B!zj&dO2S1iO2S1j!sN$hQ1i!sm&i!t5'0!s=%p,4NI!su2IO2S1k!su&I!su&lO2S1m!sN$kQ1l!su&n!su-!s=%^fFf0f<O2i211!y6%1!xO$!zB1r!y3+!sF$1g00lYS1ng00hES1oO1g00m9S1pQ!s3&n7S1qQ11!#oJ$rg00nUS1sQ11!sE$o3S1tg00oWS1u!s;&10BS1vg00F?S1wQ1wg010aS1xg011eS1yQ!sQ&Q1vQ!sG$Q!sB$2IS1z!tc$134S1{Q11Q1EO2S1|g017VS1}g014cS1~!sA$HO2S20O4g00KFS21O7S22g015FS23Q1wO1Q22O8g018=!tA,xO2S24g018_f0f2g00eJg00D<S25g019QS26O2Q1:Q!s6$:1f0f2O2Q26O3dg01:]!tK$5f1O3O4S27i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!wj$5!sr$Bf0!zR'f!uN'8!|G-5f0Q17fsO1!xP%67__arith!sx$6i277__sat36!s7$7i282H6!t/$8i292H5!s2$9f1f0O2n20010!s#$12!s/&!s^$1i2:2H4!sR$:i2;2H3!s2$;!s^E<2H2!sR$<i2=2H!uS%=!s^=i2>2H!#3<$>i2?1H!s1$?!sW?@!uZ&3!tB$@i2A!s7&4!s7$Ai2B!s7&5!s7$B!v&%f0O6!#9n5[O1fZO2S29O1Q29O!#;4-P!#8K%!sG%:!~j%2:!|T&29O!#>+<\O1f[O2S2;O1Q2;!s}5!sG+<!s}&<!s}';!s{<]O1f\O2S2=O1Q2=!#;j8]!t/&!sS&O2Q2=!#H:2!sw'^O1f]O2S2>O1Q2>!tt5_O1f^O2S2?!tt&?!#3I&A!#7E%f^!u|,!#:e'8f0!#69$!s5%9f1!s5%!#OF'8f2O1Q19!#{c$!#Il'=!sX'>f4!sX2<f5O1Q1>!#uK$p!#Ox&QQ1R!s[$AQ1@f8!sI%8!sb%<!s/'!#8P,9!#7y,9!#>W,T!sL+fk!u/$fkQ!#g:+!vV3<O1flO2S2@O1Q2@!vV5=O1fmO2S2A!vV&A!vV0!sE&!xW<>O1fnO2S2BO1Q2B!xW9>!t:&!sS&O2Q2B!xW%i2C2RGpB112Ci2D2EW!s2$Di2E2Hn!s2$Ei2F3R11!s3$Fi2G3R1!#3j$Gi2H2R9!s2$Hi2I2R8!s2$Ii2J2R7!s2$Ji2K2R6!s2$Ki2L2R5!s2$Li2M2R4!s2$Mi2N2R3!s2$Ni2O2R!#9d$Oi2P2R!tG%Pf`!un$!s%;!yd&g00MIS2Cf8f7f6f5f4f3f2f1f0O9!y~0Q2Cf9!sL3!sJ'!z;,Q2Cf:!sO3O9S2D!zS$Q2D!zT0!t'%<Q2Cf;!s^3!tO1>Q2Cf<!sL3!tO4!sq$=!sO3O9S2E!{#$Q2E!{K0!#S#%Q2Cf>!s^3O9!#S<04!tT&?!sQ3O9S2!#^y$Q2FO1S2G!u-%2Gp!#Nh+!|W&Q2Cf@!si3O9S2H!tn&H!|p&!s0+!|q,Q2CfA!sd3O9O1S2I!{s&I!#H^5Q2CfB!s_3O9S2JO1S2K!s`&K!#@P'Q2!#YT'!}q,|!}q%|!tU&!sx4!wP%!~-4Q2CfD!sT3O9O1f}O2S2LO1Q2L!~C4Q2CfE!s^3O9S2MO1f~O2S2N!u+&N!~[/Q!sF'!s$%g00doS2O!ta/fAp+01@O2S2PO1Q2P!~_8Q2CfF!tP3O9S2QQ1PfB!si+RO2Q2PO2S2SO3S2Tf1Q2O!vO&F!v\/EO2S2U!#4=,;fFfE!{o+S2V!sR,DO2S2W!s6,CO2S2X!sb0DfC!{&+S2Y!sB+f@!sw+Z!s;$3Q14fCf?O2S2[Q14f?!zP&S2\O2S2]!t5'Af?fCO2!tK%^!sb+Q15!uW&_!w5$P!#Ap%`O2S2a!sJ-RO2S2b!sJ$R!#<\&PO2O2S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2lO2Q1cQ1eQ1fQ1g!#Ml$!uy%mQ1^Q2W!#H=-fEO!#OT1S2n!#MW-fF!#MV32o!#O:4fFO!#O51S2p!#O8&AfEp+01D!uD%q!#O9,AfFp+01!tS$!#I|0AfGp+01!s}$S2r!tr3s!#OK0AfHp+01GO2S2t!u#5u!#Q;52tO2S2v!u'3w!|W/!s|%FO2S2xO2S2y!we$xQ2rO2S2z!yu&MO2f6!sZ,Jp+0!#3I$S2{!uK$PfKp+01IO2!uT,J!s8&!sN%|!zk,LO2S2}Q1BfL!vy&K!sJ%~!sG&QO2S30f!#?u%fNO2S31Q1BfO!sV&N!sV$!#Nv,fOO2S33!sJ&HO2S3!#Q[%fUO2fBQ30Q1BfR!sB&5!#PU'!#P0-!sU$Z!#P'5!#O^-!sK$_!#OY0J!#OY$!#OT$S36!#OW1!#C&$!wE$1S37!}V$nQ1oO1Q!#OF%Q1rQ!#O2%Q1t!#NU6Q!#Nl8Q1z!su$!#NG$5O2S38g016KS39Q1|O4Q21O7S3:Q!#NH&3:O8Q24Q27!#M>$!#M2$!#M%$!#Ly$S3;!#><'f0O2Q16!#Lr-S3<f0fdf[O!sb%!#LZ'Q2H8!sh$Qi2R2H7!s2$R!#KzB!#M4$!#M-H!#M$$!#LzD012<!#LhB!#Lb$!#L]B!#LR$!#LG$!#L<-i2S!#LS%!ve%Si2T!s7&8!s7$TQ2OQ2UQ2l!#4Y/2mQ2nQ2oQ2pQ2qQ2sQ2uQ!}H%2yQ2zQ2}f6Q2{Q!|>%2}Q!{{+PO2f=Q31Q!{]%33Q!{I+T!{I'!{??Y!{?G^!{?-36Q37Q3;Q!x_$cfZ!x_1!xY%!xS~!xS~!xSI!xH%!x=-VQ2k!x=Q!#<|'MfL!#=`'!xP6!sM'QfP!sM,!x\5!sM'UfT!sM,!xh?!sW'ZfY!sW,!xt?!sW'_f^!sW0!y$,p-0!sJ$!s%,g00geS3=Q1og00i1S3>g00i]S3?!#\4$>=!s-&f!s-%?G!$Hd$2g00jFS3@!sk%joS3Ag00kNS3BO1O2S3CO3Q!sE$Q3BO2S3DO3g00kmS3EO2!#6D&O3S3FQ!#^i+mYS3G!sZ$!s+,g01?eS3HQ11O1f5Q!#_2$5O2O4f2Q!s>&O4f!s[0!sL&4O2S3If5!sM-3!s2,O4!#7aAg0172S3J!sB:@CS3K!sB7f7O6!#8EA!#`%$!$MO$13WS3L!$L]%O1O2Q39!sH&3LQ1!$%`$!#8^&MO7!#8`'!#9gUg015h!tJ$|!tS-!xA$S3NO3g014<S3O!tN-!sC&P!tQ+Q!#:1+QO8!#:3Bi2U4__x!#<R$Ui2V4__x!#^U$Vi2W4__x!sP%Wi2X4__x!#_Q$Xi2Y4__p!#3\$YS3R!z}5Q13f5Q14f4!$Nj&!{k'1f2O2f3!#Oj+;f2f3O2f4O3!#C3-!#;_$!s+$U!s+$V!s+$!#UM$X!s+$YS3S!#sJ%5p+01^O2S3T!s0$f_!|v$fcfdfPfYO8!#6d~!#6d~!#6diWQ2j!#6dQ4Q15fKO2!#6X433!#;{:S!#;{FX!#;{F]!#;{;bfX!#;{~!#;{~!#;{kXQ2i!x=WJ!x=81!x=;R!x=GW!x=G\!x=<afW!x=~!x=~!x=nYQ2h!#A:YKfJ!#W8'!#A:=OfN!sM,!#A:<SfR!sM,!#A:FX!x+$!sW&!#A:F]f\!sW0!y$/RQ3Sf0Q!#7i/OfafbfPfV!#7i~!#7i~!#7ikZQ2g!y;VfG!#GH@fK!#GA@fO!#G:JfT!#G3JfY!#G+G!#EW+Q!#ER3!#DZ&f4Q3I!#EFE3O2S3Uf4!sM-4!#EFMQ!#EA8Q!#E<96O6Q!#D>bQ1|Q3OQ3N!#Cd'V!#Cd+V!#CdD!s+$U!s+$V!s+$W!s+$Y!#C333f4Q1!#mF$!#C0'f1f2!#C%&f2f3!#BzMY!}y3If^fPfUO7!}w~!}w~!}wl]Q2f!s/$[Q2\!#=TRfJfF!#=S614fNfJ!#Wm8fRfN!#=XBfWfS!#=WBf\!#C:&!}b8!#_]1!}+/2O2S3Wf!}d+O4S3X!|yZ!|:D9!|:/Y!}Q;4O6S3Z!}Q-3Y!|XN!|L/3Q14f0f1O2S3[f!#sr$!#LM$S3\!|7:Yf0Q14f]!#;H$2f]fafTO4!|$~!|$~!|$h!{nSF!vY'!{q7J!sC'!{t7N!sC'!{wAS!sM'!{zAX!sM-!{}H!{^[3ZQ3Y!znhf2Q3[O2Q!z\Caf]!#C&%f]!z\~!z\~!z\kO4Q2OQ2^Q2e!#N,TAfFfJO2!#SJ8!sG%JfNO2f!zo:Q1AfNfRO2!#S]FAfSfWO2!#ScFAfXf\O2!#Si5!#>R+!#7z7!#7p$U!#AcD!#]}A=Z!#7Y&NO3S3]Q39Q!#][,^!{Q,^!#@sN!u5-!u\$0f1O2f!$+2'!#7A&_f3!#wd/!#@V/f0fbfaf]fS!#7;~!#7;~!#7;g2OQ2aQ2d!s/$_Q2`!#VkUQ2t!{_;5Q1AfLp+01KO2S3`!#q<;Q1AfPp+01OO2S3a!#W5EQ1AfUp+01TO2S3b!#WBEQ1AfZp+01YO2S3c!#7x~!#7x+!#@[?3NQ!#y`-!#Je-!s]@8!|W$]!s]'!#8t\14!yV%!|I&5Q3_!|A<!#Ie/fP!#@Z~!#@Z~!#@Z~!#@Z9BQ2t!$Q`$!|35BQ3`!sB%!|#5BQ3a!sB%!{s?BQ3b!$S]8!$S803c!$S40!{[23=Q1oQ3>Q3?!s5$!#s>$A!s%$B!#oz&!sA%CQ3DO3O3Q!#sN0!|>e!{\G!#Ip&Q!#IR/!t6:22!|`J]Q1}Q20!|`+!#JH\6!$S-$8Q1BQ1A!#oY$!$Y3$!#S^>!#Bo$!|k&O2!|t+f<O5!|v~!|v~!|vg!#Bt%bQ2c!#:6V1PfI!$7]&3d!#:B=PfM!#:B'e!#:B=PfQ!#:B'f!#:BGPfV!#:B'g!#:BGPf[!#:B'h!#jk:Q1Pf`!#u`'ifE!#jx~!#jx~!#jxg!#74R3dQ2v!#74:e!$<2%3`O2!#7<:f!sJ'a!sJ$!#7DAg!sT'b!sT$!#7LAh!sT'c!sT'!#I-4!#@-S!#YIB1}!#YI-j!#Hf+j!#5_H!tg'B!#HZ$Q1B!#HS$!#5D4f0!$@2+_!{$&O2Q3ifDO3!{&~!{&~!{&gO4!s$7!y0$!~u%8Q2SO1S3k!$K{,Q19!s<&l!s<&!#q3%Q3kQ3l!$Tt,!sW+<!sW&m!sm0>!s<&n!sm3mQ3n!$T:,!$T=-S!%$?53nQ1@!sr&o!#E&$3o!#Y5%!t?,AQ3o!s~$Q!tU+!tX+7!sd&p!y[$Q3p!$S47!sI$q!sI&q!|?'p!$Fl$!s$7eQ2Te!vn&!u8%!$R\'QO1p!$P<%3rO1Q3r!$Q#9Q!$RX&!sX,O2Q3r!$\e$e!xt$C!s+$D!s+$E!s+$F!s+$G!s+$!$f^$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$Pi2Z6ir_ret!s6$Zi2[6ir_ou!s6%[i2\5ir_in!s5$\i2]7ir_bits!s7$]i2^7ir_hold!s7$^i2_7ir_lef!sh%_i2`6ir_p!sx&`i2a!sX$av!uG%ai2b7ir_nex!sH%b!$\v6i2c1in0112c01019112b12a12`12_12^12]12\12[12ZfZfVfRfNfJfFfBf>f:!st$]!sp$!|Z%!vd&!~$H!v~&!}ZB?!s+$H!sLHI!sL+1!sL>J!sLHK!sLHL!sLHM!sLHN!sLHO!sLHP!sLBEi2d2HR!s2$di2e1!zF%ei2f1r!s1$fo").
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
