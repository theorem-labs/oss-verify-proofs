(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface ZChecksum AdlerModel DeflateLz InflateState InflateArms. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateArmLib.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_infl_pure () := KReplay.lz_vm "##XuI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z:AdlerModel;adler_canon!tU,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!u4?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!v}~el4lo16!t0u9ZChecksum5ABASE!u:~el4hi16!y282eq!z]w!uT,=!z\$32_modelK!tR19Datatypes4list!x]/!sF81!txvDeflateLz<!tx'len!{Z=9mod_small!sI<>pow_pos_nonneg!w>84True!}K>:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!sW'!s{;6modulo!swCdiv!swJ3div!sC<7div_modC!#4B7no!#3B=add!sC=mu!wA==mod!wA$bound!sMAneg!sM25!v&$8PreOmega1Z;div_0_r_ext!sL>mod!sL'I!vz5:ZM!s1';!tV%!zw$00I!{SA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op205!spE7!sIE1!#;N=N!#5J>!v[$1!sF<6option!uCK3!w+F5!xW<8B!sJ&C!{H@CZ!sT$Checker_soundK!#9o:1!yN=bool00K!sFA1!tZA=!tZ0C!|><4fin!#4T86eq_i!u7/!#?k<!{&G3!v$83and!#BC=7div_pos!~l@1!u588!u5%_r!#8`<shift!sF=4lxo!sdC!#74<4la!#7'=4ones!#85<lor!#>+~:!#G\%sub!tR<8ltb_spec!zf<8BoolSpec!#=a=3lt!t1=3subK!{+@!#9&/!~IE5Psatz06!sOK!#4,<3nat!sEC1!u2N1!{$@3!#6FD!sIF4!w/<?!zj%_mul_pow2!xc>xor_lorC:!z<q4UnpW1P;Z_infl_pure@land_shl16!#E&%!tB~!tB&8mod!{]$!vlE5!vC=add_comm!sH<<eq_decidable!#KA8or!#>X7!ze84!t|>3Pol!#<S?Z!yQ8!t685!sOK7!#8>E7!ssD3Op2!#;M3!v=%5Fals!#JA>!{8%r_!#8n$!{8>9!y|$ones!#<^<prod!#Oo~um3adl".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma NEEDBITS_have1 : forall n s c r, 0 <= ir_have r <= 1 ->
  NEEDBITS n (mkW s c r)
  = if ir_bits r <? n then
      if ir_have r =? 0 then ALeave (mkW s c r)
      else if ir_bits (pullr c r) <? n then ALeave (mkW s c (pullr c r)) else ARun tt (mkW s c (pullr c r))
    else ARun tt (mkW s c r).
Proof.
  intros n s c r Hh. unfold NEEDBITS. rewrite NEEDBITS_k_S.
  destruct (ir_bits r <? n); [|reflexivity].
  destruct (Z.eqb_spec (ir_have r) 0) as [E|NE]; [reflexivity|].
  rewrite NEEDBITS_k_S. destruct (ir_bits (pullr c r) <? n); [|reflexivity].
  assert (H1 : ir_have r = 1) by lia.
  unfold pullr at 1. cbn [ir_have]. rewrite H1. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma pullr_hold : forall c r, 0 < ir_have r < 2^32 -> 0 <= ir_bits r <= 56 -> 0 <= ir_hold r < 2 ^ ir_bits r ->
  0 <= arr_get (ic_input c) (ir_next r) < 256 ->
  ir_hold (pullr c r) = ir_hold r + arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r.
Proof. intros c r H1 H2 H3 H4. exact (proj1 (proj2 (proj2 (proj2 (proj2 (pullr_facts c r H1 H2 H3 H4)))))). Qed.
Lemma pullr_bits : forall c r, 0 <= ir_bits r <= 56 -> ir_bits (pullr c r) = ir_bits r + 8.
Proof. intros c r H. unfold pullr. cbn [ir_bits]. apply wrap32_id. lia. Qed.
Lemma pullr_have : forall c r, 0 < ir_have r < 2^32 -> ir_have (pullr c r) = ir_have r - 1.
Proof. intros c r H. unfold pullr. cbn [ir_have]. apply wrap32_id. lia. Qed.
Lemma pullr_next : forall c r, ir_next (pullr c r) = ir_next r + 1. Proof. reflexivity. Qed.
Lemma pullr_put : forall c r, ir_put (pullr c r) = ir_put r. Proof. reflexivity. Qed.
Lemma pullr_left : forall c r, ir_left (pullr c r) = ir_left r. Proof. reflexivity. Qed.
Lemma pullr_in : forall c r, ir_in (pullr c r) = ir_in r. Proof. reflexivity. Qed.
Lemma pullr_out : forall c r, ir_out (pullr c r) = ir_out r. Proof. reflexivity. Qed.
Lemma pullr_ret : forall c r, ir_ret (pullr c r) = ir_ret r. Proof. reflexivity. Qed.

(* [comment removed for export] *)
Lemma lor8_small : forall b, 0 <= b < 8 -> Z.lor b 8 = b + 8.
Proof.
  intros b H. assert (C : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma land63_small : forall b, 0 <= b < 64 -> Z.land b 63 = b.
Proof. intros b H. change 63 with (Z.ones 6). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma pull_shift : forall b bits, 0 <= b < 256 -> 0 <= bits <= 56 ->
  Z.shiftl (bv_unsigned (Z_to_bv 8 b)) (Z.land bits 63) = b * 2 ^ bits.
Proof.
  intros b bits Hb Hbits. rewrite land63_small by lia. rewrite Z.shiftl_mul_pow2 by lia.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma pull_hold_range : forall b bits hold, 0 <= b < 256 -> 0 <= bits <= 56 -> 0 <= hold < 2 ^ bits ->
  0 <= hold + b * 2 ^ bits < 2 ^ (bits + 8).
Proof. intros b bits hold Hb Hbits Hh. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. nia. Qed.

(* [comment removed for export] *)
Ltac pullr_rw c r :=
  rewrite ?(pullr_next c r), ?(pullr_put c r), ?(pullr_left c r), ?(pullr_in c r), ?(pullr_out c r), ?(pullr_ret c r);
  rewrite ?(pullr_have c r), ?(pullr_bits c r), ?(pullr_hold c r) by (first [assumption | lia]).

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma land1_mod : forall h, Z.land h 1 = h mod 2 ^ 1.
Proof. intros h. change 1 with (Z.ones 1) at 1. rewrite Z.land_ones by lia. reflexivity. Qed.

(* [comment removed for export] *)
Lemma type_bits : forall h, 0 <= h < 2^64 ->
  Z.shiftr (Z.land (Z.shiftl h 61) 18446744073709551615) 62 = (h / 2 ^ 1) mod 2 ^ 2.
Proof.
  intros h H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones, Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2 ^ 61) with 2305843009213693952. change (2 ^ 64) with 18446744073709551616. change (2 ^ 62) with 4611686018427387904.
  change (2 ^ 1) with 2. change (2 ^ 2) with 4. Z.div_mod_to_equations. lia.
Qed.


(* [comment removed for export] *)
Lemma land_m8_u64 : forall b, 0 <= b < 2^32 -> Z.land b 18446744073709551608 = b - Z.land b 7.
Proof.
  intros b H. change 18446744073709551608 with (Z.land (-8) (Z.ones 64)). rewrite Z.land_assoc, Z.land_ones by lia.
  rewrite land_m8 by lia. rewrite land7_mod. change (2 ^ 3) with 8. change (2 ^ 64) with 18446744073709551616. change (2 ^ 32) with 4294967296 in H.
  Z.div_mod_to_equations. lia.
Qed.
Lemma land7_le : forall b, 0 <= b -> 0 <= Z.land b 7 <= b /\ Z.land b 7 < 8.
Proof. intros b H. rewrite land7_mod. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma mod_csub : forall x, 0 <= x < 2 * 65521 -> x mod ABASE = adler_csub x.
Proof.
  intros x H. unfold adler_csub, ABASE. destruct (Z.ltb_spec 65520 x).
  - symmetry. apply (Z.mod_unique_pos _ _ 1); lia.
  - apply Z.mod_small. lia.
Qed.

Lemma land_shl16_small : forall b a, 0 <= a < 2^16 -> 0 <= b -> Z.land (Z.shiftl b 16) a = 0.
Proof.
  intros b a Ha Hb. apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.lt_ge_cases n 16).
  - rewrite Z.shiftl_spec_low by lia. reflexivity.
  - rewrite (Z.bits_above_log2 a n); [apply Bool.andb_false_r| lia|].
    destruct (Z.eq_dec a 0) as [->|NZ]; [cbn; lia|]. apply Z.log2_lt_pow2; [lia|]. eapply Z.lt_le_trans; [exact (proj2 Ha)|]. apply Z.pow_le_mono_r; lia.
Qed.

(* [comment removed for export] *)
Lemma adler32_model_len1 : forall a c, adler_canon a -> 0 <= c < 256 -> adler32_model a [c] = adler32_len1 a c.
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_infl_pure ()) [] "#&\@p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10Q10g000Nf1O1g0027S11Q1!s1$RS12g002nS13f2O2S14g003LS15f2g003hS16g004ES17g004cS18g005HS19O1O1S1:Q17Q18!s%1!sB&;!s,%<O1S1=O1S1>O2S1?O!t8$@Q11Q15g005mS1Af2!tl$7OS1BO2!s?%91S1Cf2O1Q1BO2O2!sX$4Q15f2!tD1=O1!t9%DO1S1EO2O2g00:SS1F!ut%:mS1Gf4g00<WS1HQ10f3g00=7S1IQ10O1O3!sY$=WS1Jf4f3O2O3pB1000f0!tE$2Q13f4O2S1KQ15f4Q!u>%!u;%Q1Af5!tu&!s5$C!s5+!sI/6!sI1!s5,!t-'6O2S1LQ15f6Q!u=%Q!u8$Q1Gf8Q!u-%7Q!u%-Q1Jf8f7!t|1!t:$8!t:19!t:49O2S1MQ15f9Q!vQ+?@S1Nf;Q1?g00?cS1OQ1:Q!w~%P!sq$3Q1:O2S1Q!sm%!sB$!s?'?O2S1R!tW%!s+%S1S!sN'!s\$Tg00@KS1Ug00@gS1V!t,%f1O3pB0000i202HapB0120S1WQ1TQ1U!si'!t-$X!t-+!sI$Yg00AKS1Zf=Q16Q!zN&!z1$[O2S1\O2!ug&=O2S1]!sr'\O2S1^!s4%g00B<S1_f?!s>&`O2S1a!u?/g00B\S1bQ1_f>!tX&cQ!t+,Q1cO2Q!sw-CMS1dQ1_f@!sT$!t#&eO2!s|/Q!v~&!tx$fQ!vs,!s7$g!vv'!sa$h!vv1i!v9'!va%[!va,!v['j!sH'^!vP1kQ1ZfA!td&!v8$AO2S1lQ1X!tM'_fC!uZ&m!u#1g00CjS1nQ1_fB!uO,g00DKS1o!zl'\Q13O3S1pO1S1q!s<'mg00DdS1rg00EAS1s!sO$dQ1m!sk$O2Q1_!s3,!{8'g00E^S1t!s@'Q1h!{'+!sW$_fD!t{&u!vI&v!zQ&v!sq&!so+FES1wQ!sN&!sI$!tx$2S1x!}\'\!sz&E!sz&y!sz&z!vL&z!sW$!sz/lS1{Q!sN&Q1p!ud'!xk$F!sl&|!sD&3!uL-GRS1}Q!sA+!s_+!tM$G!s_&~!sD&~!s_'!t#$!s<'!sT'H!sT%20!s>,nfI!wf&!w\+?!w\%21O1S2!#3`%fJQ1rQ1s!sD$dfJ!#5,'_!s2&S2!#5b,Q1t!s=&Q1R!wL/fK!sS&4!vv%2!#5v&!s^'w!sH&!w&$!tW$2S25!w;'?Q1_fL!si&6!w0%26!w00Q1{!sH&Q21!w&+fM!s[&7!vz-Q1}!s>&!sQ-_fN!sQ&8fN!vk-!s=+9!sM&O!s6&:!ve&P!vr&!{,&fQ!vO'\Q1dfQ!y5%2;!vR%!s5'<!vR1Q!zx7fR!sS&=!vR&=!zm0Q1w!sH&Q!z\1fS!s^&>!vG&>!vG4S!zK4fT!z@3Q1}!s;+!z:,fU!s9$fU!vA/U!z,-fV!s3,!#9A&VO2S2?Q15fVQ1EO2S2@!sC,XO2S2AQ15fX!y&&fLQ!s7%Y!sT&B!sT,[O2S2CQ15f[!wN&D!sC,!ul$EQ15f\!sq'V!sA&]O2S2FQ15f^!s^&GfMf1O1!#5+'f@O2S2H!uL%fR!#?=$!#7V%f:O2S2I!uh'0Q1Ig00H8S2JO1g00HdS2KQ!s3&IDS2LQ10f1O2S2Mg00IbS2NQ10!sE$J@S2Og00JdS2P!s;'KOS2Qg00KnS2RQ2Rg00LNS2Sg00LnS2TQ!sQ&Q2QQ!sG$Q!sB$MRS2U!#@P$N=S2V!ti$9O2S2Wg00N`S2Xg00OGS2Y!sL%OjS2Z!sL$!uH$[g00PMS2\!#AY$3O4g00PkS2]O7S2^g00QKS2_Q2RO1Q2O!tT7Q!tk9Q!tf$Q!t;&!~+$`g00QmS2aQ2WO4Q!t2%bQ!t,&g00RTS2c!ss9bQ2^O7O8O8g00S8!sK,SO2S2dg00SZf0f2g00TLS2eg00TfS2fg00UFS2gO2Q1FQ!s6%ff0f2O2Q2gO3dg00VR!tr%f!uw$S2hi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124!sr$5f0!#4|%!yT$!xw$iQ1@!yW%!s++124f0fbf3f4O3i257__arith!s~$5i266__sat4!s6$6i27!s6%0!s6$7i283H17!tE$8i293H16!s3$9f1f0O2n20010!s#$12!s/&i2:3H15!sM$:i2;3H14!s3$;!sZ?<2r1!tB$<i2=2q!s2%=i2>3H13!s3$>i2?3H12!s3$?i2@3H1!sM%@i2A3H1!u&%Ai2B2H9!s2$Bi2C2r!s>%Ci2D2q!s2%Di2E2H8!s2$Ei2F2H7!s2$Fi2G2H6!s2$Gi2H2H5!s2$Hi2I2H!vB%Ii2J1r!s1$Ji2K1q!s1$Ki2L2H!tw%Li2M2H!tv%Mi2N2H!tu%Ni2O2H!tP%Oi2P1H!s1$P!s+$7i2Q!wA%!sS%Qi2R!s6%!so%Ri2S!s6%!t3%S!s+$6i2T!s<%!tw%Ti2U!s6%!u;%UO3!#6U+;!yF$f;O3g00W1!s<&<!y\&!#I'$df!#=V$S2jQ17g00WMS2k!#LU+2k!s%B!#N6%2l!#L}$!s$/S2m!s/'n!s,%oO2i2V1z!y5$Vf2f<f0O6!tW&<!#83$2oO2Q1tf=!#:^7>!t|&p!#:^%p!#:^1PQ1SQ1WQ1YQ1Zf@!sT&qQ2H!#6w'Q!#Dv$!s?$r!#EA0S2sQ1bfA!sD&tQ1l!s]-dfC!s?&u!s]3vQ1fQ1iQ1jQ!#Fj$!#DM%2w!}e&DO2S2x!#Fm,|!si3yQ1nfE!t/&z!#>:+F!#>:/F!sG&{!#>:$!s5'|!#>:+S2}Q1t!s@+~!v`3G!s?%30!v`%30!v`0S31Q1w!sK+!#>F3H!s?&3!#47$33!#>F/S34Q1{!sK+5!#>L/I!s<&6!#>O,S37Q1}!sA+8!#>U/J!s<&9fJ!sV,:!#Da%!s@$;!sP&K!s6&<!s6$n!#C]&3=Q!#EJ'M!#EJ+27!v[%!#CN%3>!v[-3?Q1t!s@+@!#EI/28!z3&8!#>H%!sZ'AQ1w!#CZ&3BQ!#E:-2:!vG%2:!vG2CQ1{!#C~&3D!#E6/P!}X&!vD-EQ1}!s>&S3F!#E9/Q!s<&GfQ!sV,H!#DV%!s@$I!sP&R!s6&J!s6$!#@o&RO2S3KQ15fRQ1EO!#T\,8O2S3LQ15f8!}L$S3MO2S3NfH!sG&TO2S3OQ15fU!sa2WO2S3PQ15fW!uC&!s@'<O2S3QQ15f<!s{&!tO$SfR!sG&YO2S3TQ15fZ!#4n$F!#B1'M!uU%fJ!#B#0BO2S3U!uq'VfLf3O1Q3Vp-!#B6%Q2JO1Q!#B+%Q2MQ!#Ap%!#?e;!#?|V`Q2XQ2Y!s2$[Q2\Q1<O1O3S3!#@#'3X!#@#&Q!#?z;g00X2S3Y!sE7f3O6O7O8Q!#At_W!tv$Z!s2$!wF$Z!tn+[!tnEQ3[O7O8S3\O8Q2dQ2!#??$!#:b$!#:X$3!#@C$i2W4__p!#@Q$W!wR'hQ11Q2if!#7Y,5f1!tX&]!y=$!#_S%2o!|=/!#VN-4!s+$Wf!sb$!#79$fCfQfVO!#=H$5i2X7!#<%$!#=}$Xi2Y!s7&!#;m$Yi2Z!s7&!#<L$Z!tt$>!s+$?!#@E<!sF$@!s+$A!sL?212C!s+$D!s+$B!s+$E!s+$F!s+$G!s+$!#>N$J!s+$K!s+$I!s+$L!s+$M!s+$N!s+$O!tt%i2[!u,&!u`%[i2\!s7&!#>N$\!s+$Y!s+$Xi2]!sC&!#A0$]i2^!s7&!#Ae$^!s+$P!#8m/!#<e$S3_!#8m%_!wO&g00XV!#;P+!#<v%3`O2S3a!sP$`!x4&bg00Y1!sH$!#<~/2qQ2sQ2tQ!#;t12wQ2yQ2zQ2}Q2~Q31Q32Q34Q35Q37Q38Q3:Q!#88$!#8-$3=Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3HQ!#5D$!#5:17O2S3cQ15f7!ts&dQ3OfEQ!#bk$:!s;&e!z[$?Q2@Q2A!#P@$!#P6$2CQ2DQ2EfVQ2FQ2GfJ!#4B']!z`'ffN!#4E0FO2S3g!sE'hfP!#4E$h!#4BY!#LD'Q2b!}2CS3i!t4$!tV$0O2S3jQ2i!|Q/S3kf0fcf5O!s_%!yU%X!yU-!{y%;!|#%!{yB?!|#%!sLBA!s+$B!|GN!|A;!|5%!|G/!|A;P!uB'212[!s+$!|10!s+$]!s+$^!zk~!zkJ3cQ3dQ1h!zW%!zM/1h!zM51h!zM2!zA+!z'0!z$1g00YRS3l!yw&!z2&3X!yf;Q1hf!w^%!y8~!y8~!y8pO4f1O4!wp$aQ3bO2g00Z0S3m!x-$_g00ZNS3nf?!#jk$3oQ1!#]M&F!#Xz$ZnS3pg00[LS3qQ1_Q1rQ1_f0Q1BO2S3r!s9+g00[lS3sf@g00\JQ1[O1S3tO2!sP$f?!s/&S3u!s0&!tA$Q3u!tc$\hS3vQ1sg00]ES3wQ1rQ!s+%!#m3$\O2S3xf?O2S3yO1S3zQ1eO2O1!u#%3zO2S3{O!#3T$VQ!uW&`!u@+Q3pQ!u6-Q1_Q3nf@!tR%!uj%!ta$!sF$3r!t}-|!t}1|O2Q!t75d!#o{&3}!tA>!#Qp%!t9/1_Q3x!v@3~!tA1~!tA6f?!uQ?1d!vR'4!tA/!t#8vQ1s!w1&3zQ2j!vs1!u_2!uU;3r!t'G40!wx241!wxM40!vV-f0!vM,42!tG0!s5$!t#4!u/:f0!wH$y!sp&3!sp13!sp8!zT%`f>O2S44O1S45!u'940f0!sw/!s4$!sv-!s^$g00^lS46!#}A%!#Vv%47Q3y!|#$_NS48Q15Q!s9&Q12Q3yQ47!sD$`2S49!sA'O3Q!s3%!|D%!#Uj$f@O2S4:O2Q2fQ!sp+1rQ2rfAO2S4;!sz%4;!sz$!#PJ,fQ10f1g00`OS4<!s{&D!ym&=fCO2S4>!#XK$4>n!#5O&20000S4!#o'%4?!#Bk%f1!tH,!#v7$!sm$@f!w>$AO2!#XW2!#Ud%4BQ3g!#Wx+33O2S4C!#>V'!t:$DQ1b!#UV&4E!#?&%GO2S4F!s`-6!#We14G!#XP2!#r%%4!#P;&JO2S4I!#XP+2!si4JQ1n!#Ty&4K!#XP+LQ!#XP-L!sG&L!z|$!s5+M!#Ts,4NQ1t!s@+O!#XP2M!s?&P!vt&!#p|$!#K2'4QQ1w!sK+R!#XP2N!s?&S!xX&S!#U/04TQ1{!sK+U!#XP/O!s<&V!#U2-4WQ1}!sA+X!#XP/!th%S4YfP!sV,Z!#Uz%!s@$[Q10Q2!#XF&!#U8%4\!#XF+S!v['?Q1dfS!#W`%Q!#r1$!sS$]!vX/^Q1t!s@+_!#vp2T!s?&`!vX&`!#XW04aQ1w!sK+bQ!#vk1U!s?&c!vX&c!vX2dQ1{!sK+e!#Xa/V!s<&f!vX0gQ1}!sA+h!#Xd/!#Vu$S4ifW!sV,jQ1d!s@+k!sP&!#s$$S4l!s6$1Q3LQ3M!ul,!}b$f8fYO2S4m!#JG$4n!uv&n!}F'JQ2IQ15f;!sG&o!#KB+;O2S4pQ!s9-!sz&<f]O2S4q!sY&r!sz&r!sz'OQ1]Q15f!~t%S4s!sz,`O2S4tQ15f`!#t}$4u!t+3@faO2S4v!sc&w!t+&w!t+'!#ts&bO2S4xQ15fc!sq&y!t6,eO2S4zQ15fe!vD&{!t63D!sK%|!t6&}!t6&}!t6'`!sq&gO2S4~Q15fh!sq%50fN!#M\'l!wi&51!#u|+4!#ur%S52fTf3O1Q5!#B&$0Q1HQ2Jg00`lS53g00aXS54!#8M$bAS5!#8X%bjS56Q56g00cIS57O1O1S58O2S59Q!sV$Q!sQ$Q56Q!sD$2S5:!s9'7O2S5;O3S5<O3g00chS5=O2!#Gv&O3S5>!#G{,dTS5?!}B$LQ10f!#7J$!#H5%O4S5@!#OFC!#uID4!tb$AQ2Xg00e2S5BQ!#Zo%!#wK$!$:c%2S5CO3S5D!#Zv&5E!#[xB!#[@-!tmV5C!#\B+1EO2!tG+F!#\?C!#_9Bag00e!t3%DQ3ZO3S5G!t,&!tbBGQ2XQ!#]s'O7S5HO8O8!#]MD_4__x2!s4$_!z-'!#<[%f0f1O2O2S5IQ3!}S$3!|C%5J!{~3!$<g$5K!{~%5L!{~%5L!{~&S5M!#;C-!s++!#]t&_f0flfKfYf<f8O!#N:$!#N@:8!s+$!#wH21!#Mr1:!s+$;!sLB!#^A81!#^AG1!#^A~!#^A&!s+$!#NfA!tl$Pf0O!wY$4A!#Bj%!#AI,4BQ4DQ4EQ!#@F14HQ4JQ4KQ4NQ4OQ4QQ4RQ4TQ4UQ4WQ4XQ4ZQ!#<b-4\Q4^Q4_Q4aQ4bQ4dQ4eQ4gQ4hQ4jQ!#9Z$!#9P;m!#6&%m!#9</!#8w$!#9$2q!sR&q!#8l/!#8b$4tQ!#8N/!$9A%!#8J%O2fVQ4xQ!#7~$4zQ!#7j/|!sR&|!#7V+4~Q!#7B'!#76'!#7&,!#fI&!#7,%Q53!#6K38O1S5NO2S5OQ5<O3Q!#692P!#^8'!#5pE!#4b9!#jlEQ!#jg94!#jg$S5Q!#5N`DQ2aQ5A!#5F'R!#ka``!su$C!su+S!#6=dQ!#8U,T!uDE!#601U!#60F!#6$$!s+$W!y2-!#lX&3!#Cg'5!#?Z$rf1f2O2!#:m%W!#>^%3O!#MD,5K!#6,%K!#6,'X!#6,@!#m%-!#Ja%5YflfKfPfYf9O!#lf$!#6@P0!#6@G0!#6@G!#m[~!#m[Q!s+$!#6@Ki2`1bn200212`!tp$0211000!s'$i2a2b!tz%a!s+$`!x3,3z!x3%3z!x3&eQ11Q3jQ15f!#t&%5ZO2S5[!#WU&rf1Q1d!$&]&5!s'$]!s@$!#Ud,3r!#UU$2!#X`0f2Q1d!$'^%O2S5^O1S5_!s5$f!s7$`!#Vx45]O1S5a!t02f0!#`M$5b!t2$!s_-!sQ%46Q47Q5^O2!#UX+!s4$12Q5^!#9b$!#V8$5^!#VE/f3Q2uO2S5c!#V>3f4Q1d!#Ue&5dO2S5e!sx&e!#VH8!#?M%6Q2{O2S5f!vo$Q5f!#V915g!|X&g!#8/&!#V9+f5Q1d!$,I&5hO2S5iO2Q2eQ!#Z7'2|fEO2O1S5jO!#P`&6Q5jO3S5keS5lQ5k!#Vj2!$'S%5m!~8&IO2S5n!#V:,<O2S5o!~$/S5pQ1b!$']&5qQ4I!sV,4L!#V#15r!#Vj2!$'6%5s!tA&MO2S5t!#Vj,:O2S5u!sl1vQ1n!#TW&5w!#Vm+O!#Vm+4VO2Q!$H-$!sL$x!#S1,5yQ1t!s@+z!#Vc/4Y!#<E%Y!zN&!sZ'{Q1w!#Tj&5|!#VY/2<!x_%2<!#Ru05}Q1{!$Hs&5~!#VO/!$H:&!#Rr+60Q1}!$Ht&61!sT,2>fS!sL,2!#Uc%!sL$3!st$_!$H$%S6!$>n$n!#T9&65!#VL+V!#VL+4f!v:%!#T-%66!v:-67Q1t!s@+8!#VE/4i!v:&i!#V;069Q1w!#TL&6:!#V;/4l!v:%4l!v:16;Q1{!#Tp&6<!#V1/Y!s<$!v:0=Q1}!s>&S6>!#V-/!$,B%Z!sS,?Q1d!s=&S6@!sM&!$IW%6A!s6$!#S,&LO2S6BQ15f!#IU$S6CQ!#J,1Mf9O2S6D!sF&E!uz%6E!}L'K!sq&NO2S6FQ15fO!sQ&GQ11Q3QQ3R!sz3Qf=O2S6H!sO&I!sz&I!sz'!$Z8%f>O2S6JQ15f!#av$S6K!u2,!uE$LQ!s9-!t+&UfAO2S6M!sY&N!t+&N!#E'+1lQ15fB!sG&OQ11Q!#U8$g!#M'$6P!sz3Yf!s>$Q!sY&R!sz&R!sz'!$^$%fiO2S6SQ15fj!sq&T!u$,lO2S6UQ15fl!wT&V!t63]fIO2S6W!t6&X!t6&X!t6'g!sq&nO2S6YQ15fo!sq&ZfR!$N@0!tL$[!y''\fV!#WE&6F!s;']fXf3O1Q6!#:J$0Q!#Up+!#F]E!#TL~!#TL,!$1]+6^!su+!#RqH!#Cg$!uR'!#RX+!#9h$!#Q~DPfdf^fDf@!#Q~<i2b3H19!t8$bi2c3H1!#Br$c!#Q@A!#RZ~!#RZ~!#RZ{i2d6heq_a!x7%d!#CP+Q12Q5i!#?4$!#=O45mQ5pQ5qQ!#<L15sQ5vQ5wQ5yQ5zQ5{Q5|Q5}Q5~Q60Q61Q62Q!#98$!#9-$65Q67Q68Q69Q6:Q6;Q6<Q6=Q6>Q6?Q!#6G$!#6='6BQ!#6%-6D!}_&D!#5m+6FQ!#5Y76H!sR&H!#5E+6J!#4v%!#5#16M!sR&M!#4k/!#4a'!#4W-6Q!sR&Q!#4C+6SQ!#4/$6UQ!#3s-6W!sR&W!#3_+6YQ!#3K'!#35'!#3%5!#R`e!#OdE!$>{'!~Q,SO8S6_!#3XB!#R%E!$3W+!#P6N!uv&1^Q14!#6?&`Q5WQ14Q!#OKB!#3R%2f^fE!#^RAb!#3D70!#3DG!#O^~!#O^~!#O^g!#3:0!#O_;!sO$!#OY35!$>4%5!$>4&eQ!#OD'3vQ3qf1!#Mr$6a!#UG$!#N7%f!sE$1sf!$+l$f4O2S6b!#No11sf!$$|$S6c!s`+Q3vf0f4O2Q!sV-!#L0%vQ6cf3O2O2Q6ag00f8!tM$!#LO+5cO1S6dO!#F\&1Q6dO3S6eeS6fQ6e!sP,4>O1S6g!sP+4Q6gO3S6heS6iQ6h!#Lr2!#|-%6jQ!#{|-1_!#M3&6k!#LB16lQ1b!$RW&6!#MQ&HO2S6!#MQ-;!s]3o!#Ly2!$o;%6p!si&KO2S6q!#Ly+3>!si3r!$RP%!tH$s!#Lv+M!#|e/!#{V%6tO2Q4P!#Ib-u!$RP%!sE$v!#Lv0S!x~%4S!#Lv06w!$RP%!sZ$x!#Lv/5xO!#RW$x!#Ib1y!$RP%!sZ$z!#LH+4[!#I[/{!$RI%!sM$|!#Lo,<!$R?,6}Q2;!s<$=!ya$n!#{:&6~!#L[+T!#|%/!#zu%70O2Q4`!uw-71Q1t!sE+!$sl0!#{2$5Q4c!#L[073Q1w!#Mw&74!#L[/6!$sS%6!$sS0S75Q1{!#Mk&76!#L,+4k!uw/77Q1}!#M^&78!sM-lfX!sL,9Q1d!#MP&7!$s>$_!#M2&7!$Xf$1Q6nQ15f!#K#%7<Q1gfGQ4I!#_K$!s;%=!sN$FQ15f!#J9$S7>Q1gfM!z>&PO2S7?Q15f!#Il%7@Q11Q2HQ15f@!s9&AQ1gfSQ3UQ15fC!s;&!$pp,CO2S7CQ7BQ1gfXQ6[Q15fF!sN&D!tP$SQ15fi!#JL$7EQ1gf_!sc&kO2S7F!#JN%!sE$G!sX$YQ15fn!uh&HQ1gfi!sX&pO2S7!u\$q!sE&JfV!#J5&5n!va'KfZ!#J'&3K!s;'Lf\f3O1Q7L!$Hs3!$Al2!#=VE!#vR%[!#vR'!$BF<g!$BF&S7M!#8#,!#H/'e3H2!#9z$e!#;h$!#:HAc!#;h$!sLB!#I%$:!sLB!$Cj~!$Cj~!$CjU!s+$di2f6heq_b!wk%fO3O6Q3pQ!#;>$g00fa!s2$g00gCf1f3Q!#9g$!#9C46jQ6lQ6mQ!#8916pQ6rQ6sQ6uQ6vQ6wQ6xQ6yQ6zQ6{Q6|Q!#5916~Q71Q72Q73Q74Q75Q76Q77Q78Q79Q!~`%!~V/7<!s/$q!~J%!%;65!s%+D!$l$57NO2O2!#33$!#3%'7>!~0,OO2Q15fOQ!sP&MQ7?Q!~y+7A!sP,SO2S7OQ15fS!sS'SQ3U!~k$1Q!~t&1Q!$ad&!sI&XQ6[Q!~y+7E!t#$!$}:%!sI&_Q7FQ!~j+7H!tA,!#@T$f_!sP'iQ7IQ!~b+!~V+!~J0!$TBV!#U/Eb!#u;E!$`>K7NO2S7P!#r?+7Q!#I,DQ10Q5ZQ2i!v>$!$_C%!v7%!#?--!$y1'ffDfEO!$^U$!#Hl:!#40~!#40~!#40~!#40q!s+$f!#3]~!#3]Z5n!~v55t!~`6!}B$Q!~N8!sA$U!~F73T!~752F!}yG3iQ3kf0fdfIO!$]k@!z}~!z}~!z}~!z}{O4O3O6i2g2R!wX%gi2h2!#<C%hQ1_Q5]Q1BO2g00i7S7RQ5]!#Ns,:O1S7S!#OE,7SO3S7TeQ7T!#Np2!#vz$Q2x!#N++2!$|R1Q1b!#v+%Q6[!$}n/!#OU%7U!sW3!#NZ0!%@A$Q6n!#tH,3!sY3n!#P2%!#NG+!%@='\Q3;O2Q39!%@+3!%$x+5oQ15Q3<!#N//!%?r%!sL$!#N%,4M!#K0$4MQ!%?]5!sT$!#MT&6tQ!%?S3!sG04S!%?I3!$]R%5x!~]$n!$z6&!#Mv'!%?<'?Q3IO2Q3G!%?$3!%BT23J!#Mf$3J!#Mf/!%>v%!t+$!#s=-]!uV&]Q!%>l5!%Ab/70Q!%>e3!sG04c!%>^3!%/,%66!#55%4FQ15fG!#j6$!u%+1rfHf9O2S7V!u2%7V!uk$!$mK%7WO2O2fFQ5nQ15fJ!sd+!#cv11rfLf=O2S7!#o4%7XQ!sb&L!#d#;1rfPfAO2S7!#z/%7Y!s['Q!#d0,xQ15fb!$|q0Q1rfTfEO2S7Z!sb&Z!sb'!#p&&d!s?$fe!s`+!#r]'?!sp2XfIO2S7[!sp&[!sp'bQ!#rE'?O2!#deD!$9$;NO1S7!}:$]!sB'9Q5;O3S7^!$96&5PO3!#eLM!#dSD!#CFP!t4:^!#ChB!$6vGg00jcS7_Q10Q2[Q3ZO3!#Cm,`!#ev$!#exO6`Q3]!#Cw%4!{:54f5O2S7a!x@&a!x@&S7b!#4}-!s+2!#fH0_f2fDfEf@!$6\A!#<7~!#<7~!#<7~!#<7KO2O6Q1rQ5\f1O2g00kF!s2&O6i2i2R!xv%ii2j2!#s:%jQ1_Q44!$dY$7R!s1$!#;s0!$6`%7c!%:?/4@!#b917dQ1b!%;2&7eQ3U!sS,5d!sS3f!#;u2!%W5%7gQ6[!%:X,~!s_3hQ1n!$c$&7i!#;~+G!#;~+7UO2Q30!#`D-jQ1t!#=O'k!#<+%4CQ15Q33!#<+/S7lQ1w!#es&7m!#<2/6k!#9Z$6k!#`<1nQ1{!#fm&7o!#;o+3;!#`</pQ1}!$4g&7q!sM-<fK!sL,rQ1d!$?~&7sQ10Q4M!}^$n!$4j&7t!#<G+N!#<G+29O2Q28!uo/uQ1t!%8|&7v!#<M%5uQ15Q2:!#<E/S7wQ1w!%8t&7x!$_w2!%8_%7!$j#%7y!uy2zQ1{!sK+{!#<:+3I!uy0|Q1}!%8{&7}!sM-JfR!sL,~!$4_%?O2S80!uy$!#8d$!$M/31rf8fTO2S81!#4L$81!#9f&E!$M8;1rf<fXO2S82!s[&2!s['J!$MA+!%TU'EO2S83!se0@f\O2S8!%[T%84!#<X+!%TS'!s\$!vb$!$_d'!uE$6!so0Df`O2S87!so&7!so'[Q!$_O'!s\$8!$M{V7]!$Mh-!#<=1OQ!#;t+!$N+'!#;{O!$M$D!#;{D!$[=-!sH:!$LH+!#:zP!s+$!$K+,5VQ3]Q5JQ1KQ!#:XH!$JG'5YfgfKfPf<f8f9O!%88$!#:a:!#:;~!#:;~!#:;{!#:5$_Q3}!$w8%N!s1%!#9`/7cQ7dQ7eQ!#8j17gQ7hQ7iQ7jQ7kQ7lQ7mQ7nQ7oQ7pQ7qQ7rQ!#5|-7tQ7uQ7vQ7wQ7xQ7zQ7{Q7|Q7}Q7~Q!#3S;!%s/%!$'a%!#3A7]Q15f=!sI'!#3/0!~}&lQ15fA!sI'!~k$!~a+!~W%!#o5$!$=a'!~E$!~;@Q1!%7ha!%AtDS89Q10Q3jQ!%A10S8:f0fLfAf[!#`rA!{Y~!{Y~!{Y~!#82+3!$oL%!{c&O2eO3!{u%1`!{u+!s1$!{u~!{uP3N!{f53S!{W82HQ7A!{P:2xQ15fD!{PN89Q!z0$Kf=f_!z0~!z0~!z0~!z0GaQ15!yn'!z$-3}!#Z?%!#6w$\Q1bf?Q7NO2Q6L!zf&7NO2S8;!#@$&dfA!#lg5!#J:2!#Ie$!#Ib/4=!#_/4!%,J$Q7C!#J1,h!#^}@!%yO$Q3g!#^},0!#^}4G!u<%!%xR'7NQ13O3S8<O!#E0%fH!#GG%7NQ1dfH!uL&Q1_!s2+!#\v-!s:%!ve$!v2'=!~',1_fI!s<&!&+E%8>!vE0Q1w!sH&Q15!t\&!&/G&7NQ1_fJ!sf&?O2Q12Q8?!#]E3!sH%Q8<!uJ&1dfK!sy&!#]L/K!sN3_fL!s9$fL!#]S-!s:%!sG&M!s3+!$C+y!#<@'!$'{&7!#xB&!#<@4!#3$&!sI&R!#3g+!w4$fcO2!$nH%!$,r&!sP&YQ!%#O$f!%[P1hO2Q5!$D[&15!uq&O2fc!sG&j!w^$fk!#\p$U!#49&Y!#49&[!#49%f_f4O1Q8;Q7O!vh%g00khfSfLO2g00lN!ys&SfLO3S8@Q1oQ8@O1O2S8AeQ8A!#Hb,!#Hk9!#]f+6Q7\O1S8BO1O2!sD08B!s7'g00lh!s-%mQ!s-%n2!$}Z%Q7]O3!sM+nPS8C!s1%o9Q!#xX&8DQ59!sL'Q5:Q!sJ$Q8DQ5;O3!s$,!#J-1!#J++?!s^$!%$E,4O2f2!%$E+f!sJ'!s8&f3!sN&5O2O4O4!$F6Xg00obS8E!sY9!#^h>3Wg010FS8FQ2`!#^]&6!#K3+!$RdA8FQ!%%i$!#_M$3!%%o';O2S8GO3!s6&!%nT&2S8H!#_m+!%^uDO!uHU!%a+$!#}i'!#~kC!$38E!u9%lO2S8I!s}'!$u]97!%aFI!s=9!x0W7PQ!x'i7PQ2WO3Q8I!wh~!wh'a!wh7b!%dwa8!%,w0!sraH!sr9!$+N$!#SgNi2k4__x!s:%ki2l4__x!sB%li2m4__x!%}@$m!s+$W!#5j6pg010mS8J!#:O&FQ10f2!#`\'f4O2!&ED-Q!#<}%Lf7!#;z'8<Q!sf24!#>2'f3O2!&D--Q8;Q1!$<o%Q3dQ3d!su%Q15f6!#=a/!s+D!#U}0k!s+$l!s+$m!#V7'15fT!#=&$TfNfMfrfUfSfYfZf2fBf>O<!vt$5i2n3H!w%&ni2o!%dh$4!#E%$o!#Cs,!$=8'p3H2!%ie$p!s+$e!#F<A!$RB~!$RB5212!uQ%=!s+$>!s+$?!s+$@!s+$A!s+$!$Qf$!#jT~!#jTDo!#GL%f?!#_Q%Kf3O6Q3og011Jf?Q1[!#WO~!#WOOg!#W@5g!#NX5g!#NP5g!#NAF!$D=6!y&%!xh%!#N-~!#N-~!#N-tS8L!$C/$sf?Q3tO2g0123S8M!yH%!sD+Q3o!sE$Q8MQ3o!sA-1FQ10g01!#?>%0!s4%36!&Q}%>!&Q}+S8NQ1_!t8%17!&/;0m!$B#,8OO!%]8+!tH%!s9+O3Q3pQ5bf1O2i2q1pi2r1a!vu$12q!vu$012r12`!%[A/45Q1dQ8!#nL$!%[I+45O2O3e!#K?&Gf?Q8NO2Q1Jf?f>!sB$i2s2R!~>%si2t2R!~P%ti2u2R!#9O$ui2v3E3!#5M$v!ss,;!uy&:!&Tx2;f:!t&&w2H!#xx$w!s+$ui2x2Rl!s2$x!ynBPi2y2R!&SI$y!sREz1!t7%!&2f$ro").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma nb_enough : forall n s c r, n <= ir_bits r -> NEEDBITS n (mkW s c r) = ARun tt (mkW s c r).
Proof. intros n s c r H. unfold NEEDBITS. apply NEEDBITS_k_done. exact H. Qed.
Lemma nb_dry : forall n s c r, ir_bits r < n -> ir_have r = 0 -> NEEDBITS n (mkW s c r) = ALeave (mkW s c r).
Proof.
  intros n s c r Hb Hh. rewrite NEEDBITS_have1 by lia.
  replace (ir_bits r <? n) with true by (symmetry; apply Z.ltb_lt; lia). rewrite Hh. reflexivity.
Qed.
Lemma nb_pull_ok : forall n s c r, ir_have r = 1 -> 0 <= ir_bits r <= 56 -> ir_bits r < n <= ir_bits r + 8 ->
  NEEDBITS n (mkW s c r) = ARun tt (mkW s c (pullr c r)).
Proof.
  intros n s c r Hh Hb Hn. rewrite NEEDBITS_have1 by lia.
  replace (ir_bits r <? n) with true by (symmetry; apply Z.ltb_lt; lia). rewrite Hh. cbn [Z.eqb].
  rewrite pullr_bits by lia. replace (ir_bits r + 8 <? n) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.
Lemma nb_pull_dry : forall n s c r, ir_have r = 1 -> 0 <= ir_bits r <= 56 -> ir_bits r + 8 < n ->
  NEEDBITS n (mkW s c r) = ALeave (mkW s c (pullr c r)).
Proof.
  intros n s c r Hh Hb Hn. rewrite NEEDBITS_have1 by lia.
  replace (ir_bits r <? n) with true by (symmetry; apply Z.ltb_lt; lia). rewrite Hh. cbn [Z.eqb].
  rewrite pullr_bits by lia. replace (ir_bits r + 8 <? n) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.
