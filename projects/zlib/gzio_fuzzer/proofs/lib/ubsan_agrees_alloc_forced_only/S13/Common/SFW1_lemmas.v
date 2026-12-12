(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/SFW1_lemmas.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 10 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.S13.Common Require Export SFModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_SFW1_lemmas () := KReplay.lz_vm "##kQI47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z6modulo!sF<3sub!sC=addK!td?2!sD=8positive!sKI3I!uV72eq00!tm=mul!sC=div!sC<7div_mod!vs83not!ul@1!s~<=mod_pos_bound!sM<2lt!ue83and!uf>2le!tHAneg!tH25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!w_;1!u:29Datatypes:comparison!uE>7!sL%eK!sm;4list02I4!sg&9micr!ty$:ZM!s1';!s|%Proof00K!sRM3!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol01!z|@3!vBN2!tbK5!sOK7!tLN1!y0B!z?=!sF%!x|76VarMap1t!u~8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!z68!t|37!sJF4K!uHL1!{$>5PExpr!{tF3Op2!y9?!us$!sF=6option!xW8!tZ23!sIE!#;&G!umF5!sIE4!wRF5!v\I3!sMI5!z?<8B!t@&!sH6!~4-CZ!sT$Checker_sou!zt?bool00K!sFA1!t@A=!t@0!sR6!}d&4f!|O5!#;$$5False!#:]>mod_ad!#=|<8mul_comm!sH<9rem_mul_rC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only6Common9SoftFloat6sext32C:!t,h3S13!t1&;SFW1_lemmas9!t3%_eq!#B-76!#E{$!u|<4lxorC35stdpp7tactics<f_equal_help!u5~mas;zb_lxor_b31!t8~mas<!vG&mod32!v->and!tW~mas>land63_congr!y5p3Lib7ZBridge<!vw'ones!}:69SatDivModCZ_mod_nonneg!s,&!v><>pow_pos!sNC3pow!~984Tru!~8?:pow!t'&!#75D7!#BK=N0!xT=3ltbC4!{[%9bitvector;definitions;bv_unsigned!sPA7Z_to_bvI!sL@2bv!uk>6shift!#PW<3le!#P7<9ltb_spec0!#7};7reflect!tQ>9le!sl&!#3N79False_ind!#;HE3!t4=div_smal!#PJ<?!v&%_div_pow!|-{;!w}&_eqmK!#:m?!#G=/!#IvC2!sGC3!uGr6MState<!zl'_lit!zpA9bv_!{@&!vzy9zb!t/u!#6H%7SFModel8land_W64!ubA8bv_swrap!tX}6!tX$!#:\~mas:!u;$!#=~$!#@=y<wrap64_range!t3{5add64!t+|sub!t+~not64!#7K=o!#Dy|!wb%!#[U73and!#^U=7!#6G$s!sG<Bdiv_lt_upper!#]Y%!v`{mul!wf}<clz64_mirror!#D{~as<zb_!~U$pow!#?M<9!sI$!#KL?!#>8$l!#7/y:zb_shr_sh!#<^34Zdiv1Z>mod_mod_divide!#bN9x01!#6>|>!vD$even_mask".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Lemma zb_land_pow2_bit0 : forall x k, 0 <= k -> Z.testbit x k = false -> Z.land x (2^k) = 0.
Proof.
  intros x k Hk Hb. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec k i) as [<-|]; [rewrite Hb; reflexivity| apply Bool.andb_false_r].
Qed.

Lemma zb_lxor_pow2 : forall x k, 0 <= k ->
  Z.lxor x (2^k) = x + 2^k - 2 * 2^k * ((x / 2^k) mod 2).
Proof.
  intros x k Hk.
  destruct (Z.testbit x k) eqn:Hb.
  - pose proof (proj1 (Z.testbit_true x k Hk) Hb) as Hm. rewrite Hm.
    set (y := Z.lxor x (2^k)).
    assert (Hy : Z.testbit y k = false).
    { subst y. rewrite Z.lxor_spec, Hb, Z.pow2_bits_true by lia. reflexivity. }
    assert (E : Z.lxor y (2^k) = y + 2^k).
    { symmetry. apply Z.add_nocarry_lxor. apply zb_land_pow2_bit0; assumption. }
    subst y. rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r in E. lia.
  - pose proof (proj1 (Z.testbit_false x k Hk) Hb) as Hm. rewrite Hm.
    rewrite <- Z.add_nocarry_lxor by (apply zb_land_pow2_bit0; assumption). lia.
Qed.

Lemma zb_lxor_b31 : forall x, Z.lxor x 2147483648 = x + 2147483648 - 4294967296 * ((x / 2147483648) mod 2).
Proof. intros x. change 2147483648 with (2^31). rewrite zb_lxor_pow2 by lia. lia. Qed.


Lemma bv_wrap32_eq : forall z, bv_wrap 32 z = z mod 4294967296.
Proof. reflexivity. Qed.

Lemma swrap32_eq : forall z, bv_swrap 32 z = (z + 2147483648) mod 4294967296 - 2147483648.
Proof. reflexivity. Qed.

Lemma swrap32_small : forall z, - 2147483648 <= z < 2147483648 -> bv_swrap 32 z = z.
Proof. intros z Hz. rewrite swrap32_eq. rewrite Z.mod_small by lia. lia. Qed.

Lemma sext32_eq : forall z, sext32 z = ((z + 2147483648) mod 4294967296 - 2147483648) mod 18446744073709551616.
Proof.
  intros z. unfold sext32, sub64, M32. rewrite wrap64_mod. change (2^64) with 18446744073709551616. f_equal.
  change 4294967295 with (2^32 - 1). rewrite zb_land_mask by lia. change 2147483648 with (2^31).
  rewrite zb_lxor_pow2 by lia. change 4294967296 with (2^32).
  Z.div_mod_to_equations. nia.
Qed.

Lemma land_swrap32_sext32 : forall z, Z.land (bv_swrap 32 z) 18446744073709551615 = sext32 z.
Proof. intros z. rewrite land_W64, sext32_eq, swrap32_eq. reflexivity. Qed.

Lemma mod_swrap32_sext32 : forall z, (bv_swrap 32 z) mod 18446744073709551616 = sext32 z.
Proof. intros z. rewrite sext32_eq, swrap32_eq. reflexivity. Qed.

Lemma Z_to_bv_swrap32 : forall z, Z_to_bv 64 (bv_swrap 32 z) = Z_to_bv 64 (sext32 z).
Proof. intros z. rewrite <- land_swrap32_sext32. symmetry. apply Z_to_bv_land64. Qed.

Lemma sext32_range : forall z, 0 <= sext32 z < 18446744073709551616.
Proof. intros z. rewrite sext32_eq. apply Z.mod_pos_bound. lia. Qed.

Lemma sext32_small : forall z, 0 <= z < 2147483648 -> sext32 z = z.
Proof. intros z Hz. rewrite sext32_eq. rewrite (Z.mod_small (z + _)) by lia. rewrite Z.mod_small by lia. lia. Qed.

Lemma sext32_mod32 : forall z, sext32 (z mod 4294967296) = sext32 z.
Proof.
  intros z. rewrite !sext32_eq. f_equal. f_equal.
  rewrite Z.add_mod_idemp_l by lia. reflexivity.
Qed.

Lemma sext32_land64 : forall z, sext32 (Z.land z 18446744073709551615) = sext32 z.
Proof.
  intros z. rewrite land_W64, <- (sext32_mod32 (z mod 2^64)), <- (sext32_mod32 z). f_equal.
  change (2^64) with (4294967296 * 4294967296). rewrite Z.rem_mul_r by lia.
  rewrite Z.mul_comm, Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.

Lemma sext32_landM32 : forall z, sext32 (Z.land z 4294967295) = sext32 z.
Proof.
  intros z. change 4294967295 with (2^32 - 1). rewrite zb_land_mask by lia. apply sext32_mod32.
Qed.

Lemma sext32_low : forall z, (sext32 z) mod 4294967296 = z mod 4294967296.
Proof.
  ltac2:(KReplay.run1z (kr_t_SFW1_lemmas ()) [] "##i{p%1p%2p'2g0000S10g000NS11Q!s1%lS12g001LS13Q!s1%iS14f0g002FS15g002dS16Q!s%|g003IS17O1O1S18O1S19O1!s$YS1:O1S1;O2Q15!t,$!s6$<O1S1=O2Q1;O2S1>!sC'!s%~Q1<!t}E!s$D2!wm%3nS1?Q10Q12f0Q!u@%2f1!s0$S1@O3i201zpB0120S1AQ!xM$Q14Q12Q1>!sM&Bg004HS1CQ1=!xY%4eS1D!sG'!sL&EO2S1FO2Q!sm,CQ1E!sD&G!s7$!tY&!t/'3!s2%f1!v}$Q!w/+!sZ&Hf0!s<+@O3!tt%!t&'2Q1B!sB&!t#&f0!sM-g005BS1I!sL'g005c!tO'=g006<S1JO3S1KO1S1L!sA'H!tj$!u`%D!s5$=O2!vT$!s3,O3pB1000g006ZS1M!s@'g007AS1NQ1J!u8&Og007]S1Pg0088S1Q!sA$2!us02!us9R!s-&SO2Q1NQ1S!tK&!tI+8TS1TQ!sN&!sI$=Q1JO2S1UQ1P!s7'!t:13!t:9V!s-&WO2Q1QQ1W!so$!t:-9;S1XQ!sN&Q1K!vL'D!t+04!t+9Y!s8&J!vV-9aS1ZQ!sA+K!y1-!sw-5!},&[!sz4\!s8&\!sz'!tZ$!s<'!so46!th7!sS,If7!s3&!xv&f8!xu/f8!sD$O!|J$!s2'!tG,M!s:&Q1O!w?$!xS&f9!tz&]O!we%]!s`&!s^'T!sH&Q!ww1f:!s^&^O!wT%^!wT0Q1X!sH&!wN/f;!s9&!w'+Q1Z!s;+!v},f<!s9$f<!vV-!s:&!sG&=!v5-!v_,>!v_9!|E+!sN'?!sN2S1_!|_1_!vi,!s3,!vj-!s;'!vk2!t0,@!t04`!vN&aO!w-%a!s|&!w-+Q!sI&!w/2!sz,A!sz4b!sz&cO!wJ%c!wJ3Q!sI&!{s1!sw'B!sw4d!s3&!wf/Q!s<+!{f/!sj'C!sj4e!s3&e!{[0!s<'!sd1D!ww9!xD%4fE!x484fF!t9&f!w|1f!vq&!t'$!s3'!w|0!s;%!w|44fG!sx&g!vp&hO!wl%h!sl&!wl-!sI%!wl44fH!sj&i!sj&jO!w\%j!w\5i!vp3DQ14fI!sg&k!wL8k!wL64fJ!sZ&l!sD&l!w<0l!w<04fK!w+0f5g00:GS1mg00:ag00;G!#8d&!vD$eS1nO1!vJ+!#;/$N!#=9%O!}<$!sF08!sF%!#4'&fE!sF2@!sF%@!sF'M!sF2H!sF%!#:m+0!s%;g00;hS1og00<HS1pg00=4S1qg00=`S1r!sI%>IS1s!s1%?2S1tQ!s%7g00?QS1uO1O1S1vO1S1wO1S1xO1S1yO1S1zO1S1{O1S1|O2S1}Q!t-$Q!t%$Q1{O2S1~Q!tB'@0S2!tp&@Y!s-%A:Q17O1O2S21!s\'xO2S22O3!sr1tQ!tV$2S23!s9'uO2S24O3!s$%g00AXS25!t=+BD!s-&m!sT$=O2Q24O3S26!t$&!t[$Q!tG,tQ1|!t1%7!tL+!sJ,}O3S28!tc1zO2!s71yO2S29!sb'2!t14vO2S2:!u%'!u/+CVS2;!xF%oQ1pQ1q!si'8!tV4~!tj,2!sC323O3Q!v1,Q!v+'Q!uj,7!u#'!wr+~!sl49!wC3wO2Q!u,1Q!t~%g00DBS2<Q1pO1!uC&DbS2=!s7$g00EBS2>!s~$!s+,g00E`S2!#=>$O2f4g00F>S2@Q10O1O4f2Q!sC%6O2O4f1!sb/!s@&9O2f5Q!sX,3!s>&7O2O4O!sw$\S2A!sE$g00G:S2Bg00G^S2C!s;'HIS2Dg00HhS2EQ2Eg00IHS2FQ2BQ!sL&Q2DQ!sB$Q2Fg00Ih!s?:JLS2G!sB:K0S2H!ul%K[S2IQ!zK&S2Jg00L>S2KQ!s<&JO2S2L!u5$LeS2MO7O6S2Ng00MES2OQ2EO1Q!t79Q!t2'MgS2P!s1%NJS2Q!s1&mS2RQ16!||%!{J$S!tD';O2S2TO3Q2KQ!sa'ORS2U!w5$JQ!sj$Q2RQ18O1O2O3!s8,2R!sw-VO3O4Q!u+$8Q!t|+!vj8!s=<NQ!u]JP5!tQ$VQ!u00Q!u'219!t~1!#3r&W!tyMg00PXS2X!t\9!ts>Q2Lg00Q<S2Y!t\'6!tO+Z!tM&!shBZg00QcS2[Q2J!u#'7!vz~!tC$S!vm=6!x`/O3Q2Z!xbO!vbXQ!v],7O2S2\!vXI\Q!vS~!vS6W!vS=8!vI%\!vI8!u;CKQ!yB+O8!s$,g00RJ!sa,FO2S2]g00Rlf0f2Q1mg00S^S2^g00T>S2_O2Q1?Q!s6%^f0f2O2Q2_O3dg00UJ!tv$Jf1O3O4S2`i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!#U'$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;i2<4__x9!s4$<!u2$!s%;Kg00Ui!#C}$S2a!#DN&[!#GD'f9O2S2bf7!#G5,!sN,3f8!#DE%4Q2bf4!#GZ-!#Bx&3!#Bx$3!#Bx&!sd'!#Q9$2bf5!s\74!s\%4!s\<6!s\/!#;T$f7!s8'!s+D124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0f6f=f5fDfQfKf<fCfJf;fBf2fIf1fPO?i2=7__arith!xg$=i2>2H0!s2$>i2?2H5!s2$?i2@3H1!s?%@i2A3H1!s@%Ai2B2r2!s2$Bi2C2q!s2%Ci2D3H18!s3$Di2E3H17!s3$Ei2F3H16!s3$F!sk'G3H14!s3$Gi2H2r1!s2$Hi2I2q!s2%Ii2J3H13!s3$Ji2K3H1!t:%Ki2L3H1!sM%L!tr'M2H9!s2$Mi2N2r!u2%Ni2O2q!s2%Oi2P2H!tp%Pi2Q2H!to%Qi2R2H!tn%R!s+$?i2S2H!tm%Si2T1r!s1$Ti2U1q!s1$Ui2V2H!tj%Vi2W2H!ti%Wi2X2H!th%X!s+$>i2Y1H!s1$Y!#Ko$Q1BQ1G!#Kp%g00VF!s8$EQ1=Q!#Bf%Q!#B]%!#AV&Q!#A?%Q2NQ2]Q2`!sv$!t5%!tG%3Q2af!u^%=S2cO4O6Q1Fg00VgQ1=Q1EO2O6!tN$>!#Pc&=!#D,%WI!#a}$!tN$c!tQE!#8<B!#7\,!t{<1O!t{'O5O6g00Wlf!#CZ$YKf0O1O!#3K$0o").
Qed.

Lemma zext32_eq : forall z, zext32 z = z mod 4294967296.
Proof. intros z. unfold zext32, M32. change 4294967295 with (2^32 - 1). rewrite zb_land_mask by lia. reflexivity. Qed.

Lemma zext32_small : forall z, 0 <= z < 4294967296 -> zext32 z = z.
Proof. intros z Hz. rewrite zext32_eq. apply Z.mod_small. lia. Qed.

Lemma zext32_sext32 : forall z, zext32 (sext32 z) = z mod 4294967296.
Proof. intros z. rewrite zext32_eq. apply sext32_low. Qed.

Lemma srliw_pos : forall x k, 0 < k -> srliw x k = Z.shiftr (x mod 4294967296) k.
Proof.
  intros x k Hk. unfold srliw. unfold M32. change 4294967295 with (2^32 - 1). rewrite zb_land_mask by lia.
  change (2^32) with 4294967296.
  apply sext32_small. pose proof (Z.mod_pos_bound x 4294967296 ltac:(lia)) as Hr.
  rewrite Z.shiftr_div_pow2 by lia. split. { apply Z.div_pos; lia. }
  apply Z.div_lt_upper_bound; [lia|]. apply Z.lt_le_trans with 4294967296; [lia|].
  assert (2^1 <= 2^k) by (apply Z.pow_le_mono_r; lia). change (2^1) with 2 in *. lia.
Qed.

Lemma walk_srliw : forall x k, 0 < k -> 0 <= x ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 x) k) = Z.shiftr (x mod 4294967296) k.
Proof.
  intros x k Hk Hx. rewrite bv_wrap32_eq. apply swrap32_small.
  pose proof (Z.mod_pos_bound x 4294967296 ltac:(lia)) as Hr.
  rewrite Z.shiftr_div_pow2 by lia. split. { apply Z.le_trans with 0; [lia|]. apply Z.div_pos; lia. }
  apply Z.div_lt_upper_bound; [lia|]. apply Z.lt_le_trans with 4294967296; [lia|].
  assert (2^1 <= 2^k) by (apply Z.pow_le_mono_r; lia). change (2^1) with 2 in *. lia.
Qed.


Lemma land_mask_small : forall x k, 0 <= k -> 0 <= x < 2^k -> Z.land x (2^k - 1) = x.
Proof. intros x k Hk Hx. rewrite zb_land_mask by lia. apply Z.mod_small. lia. Qed.

Lemma land_W64_small : forall x, 0 <= x < 18446744073709551616 -> Z.land x 18446744073709551615 = x.
Proof. intros x Hx. change 18446744073709551615 with (2^64 - 1). apply land_mask_small; [lia|]. change (2^64) with 18446744073709551616. lia. Qed.

Lemma land_M32_small : forall x, 0 <= x < 4294967296 -> Z.land x 4294967295 = x.
Proof. intros x Hx. change 4294967295 with (2^32 - 1). apply land_mask_small; [lia|]. change (2^32) with 4294967296. lia. Qed.

Lemma land63_small : forall x, 0 <= x < 64 -> Z.land x 63 = x.
Proof. intros x Hx. change 63 with (2^6 - 1). apply land_mask_small; [lia|]. change (2^6) with 64. lia. Qed.

Lemma land63_64_128 : forall x, 64 <= x < 128 -> Z.land x 63 = x - 64.
Proof.
  intros x Hx. change 63 with (2^6 - 1). rewrite zb_land_mask by lia. change (2^6) with 64.
  rewrite <- (Z.mod_add _ (-1)) by lia. rewrite Z.mod_small by lia. lia.
Qed.

Lemma shiftr63_small : forall x, 0 <= x < 9223372036854775808 -> Z.shiftr x 63 = 0.
Proof. intros x Hx. rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. change (2^63) with 9223372036854775808. lia. Qed.

Lemma shiftr_bound : forall x k, 0 <= x < 18446744073709551616 -> 0 <= k <= 64 ->
  0 <= Z.shiftr x k < 2^(64 - k).
Proof.
  intros x k Hx Hk. rewrite Z.shiftr_div_pow2 by lia. split. { apply Z.div_pos; lia. }
  apply Z.div_lt_upper_bound; [lia|]. rewrite <- Z.pow_add_r by lia. replace (k + (64 - k)) with 64 by lia.
  change (2^64) with 18446744073709551616. lia.
Qed.

Lemma sext32_gcc : forall v, sext32 (Z.lxor v 2147483648 - 2147483648) = sext32 v.
Proof.
  ltac2:(KReplay.run1z (kr_t_SFW1_lemmas ()) [] "##^hp%1p%2p'2g0000S10g00[3S11Q!s1$WlS1!sA$lS13g001LS14g00[OS15f0g002FS16g002dS17Q!s%|g003IS18O1O1O1S19!s/%!s$US1:O1S1;O2S1<Q!s-%=Q16!t5$!sA$>O1S1?O2S1@O!u}&3nS1AQ10f0Q12f1O1O3i201zpB0120Q!vL$Q12Q13f0Q!sb%B!sb$Q!s]$!sA%Q14Q15f1!tC$!s'&?O2O1f0O3!sp%g00[m!sW$!sZ%2Q1@Q1Bg00:GS1C!s@%pB1000Q12O!w`$N!s<$4g001iS1Df0!t%$g004HS1EQ1?Q!x$$4eS1F!sC&!ue'!vl$S1GO2O2O2!t}-3Q14!sR+?O!uO$1!t|%!tx,5BS1H!t=,5cS1I!sg';g006<S1JO3S1KO1!s>%f1Q1DQ1EQ1;Q1F!v$&!t++!s2$O3!uU%g006ZS1L!s?&g007AS1MQ1J!wz&Ng007]S1Og0088S1P!sA$3f!vx%S1QO2Q1MQ1Q!t#&!s}+8TS1R!sM&!sH$;Q1JO2Q1O!s4'3f3!sk&SO2Q1PQ1S!sI$!sk-9;S1T!sM&Q1K!um'Ff4!s9&J!u?-9aS1U!s@+!sS+3f5!s9$f5!sR'Q1F!s:&!sG&6!s3,H!yU$4Q1Df7!s<&!xK&f1Q!x1,!wx,!wR+?!t\$S1VO1S1W!s<'!ss'8!ss22!ss1S1X!wz'?Q1FQ1X!xu%!{7%!s3'!u7,L!s;'Q!ws&!{s$Y!v|$!wi&!tJ,9!tJ23!tJ3Z!sf&[!sv&[!t>&!t<'RQ!sI&!sD$!u_$2S1\!x:'?!t<0:!t<24!t<3]!t<&^O!xd%^!xd0Q1TQ!sI&Q1V!x`+!t-,;!t-25!t-3_!sc&!y2+Q1UQ!s<+V!}3/!sy&<!sy26!sy3`!sc&`!yY-Q!s<+!ss1=!ss27!yM80Q1Hf>!s3&!yD&f?!xr/f?!xq,!s2+!xp-!s:&Q!xd1f@!v|&aO!wt%a!x:3!sH&Q!x-1fA!s^&bO!w\%b!w\3!sH&!w[/fB!w16!s;+!w0,fC!s9$fC!}8/C!v\-fD!v5/?!vP$!|i-G!|i&c!#58'@!vH'GQ1Ff@!w%&!uv&G!vH3!s:%!|9'GO2S1d!vS0A!s<&e!sL&e!sk&!vS,A!si,G!#4w/GQ13fB!sf&f!v[&f!v[4!sH%Q1c!v[,C!s9&!v[0C!sN3!v:$GO2fD!v[/!s:%!sG&E!s3'f5Q1Cg00:aS1gg00;GS1h!uj'O2Q1deO1!uo+f0!uG$f0!sE&f=Q1CQ1gQ!sZ&!z;&YeS1i!s]/8!s]%8!sH&fEQ!sF1@!sF%@!sF'M!s}1!#:&%N!tY0H!sZ%H!sE+0!s%2g00;hS1jg00<HS1kg00=4S1lg00=`S1m!sI%BDS1n!s1&!#=w$!{:$og00>IS1p!sA%?2S1qQ!s%-g00?QS1r!#=>$sO1S1tO1S1uO1S1vO2S1wO3Q!t3$Q!t-$Q1oQ!st$Q1uO2S1x!sE<tO2O3g00@0S1y!tM%@YS1z!s1%A:S1{Q1>O1O2S1|!s['qQ!tZ$2S1}O3!s$%Q1l!t0'y!s+$z!s+${!#?D$2S1~Q!ts/!sn%sO2S20Q!sl%g00AX!sF'}!sI'r!tn&CVO2S21!wC%jQ1k!t?-!uI2qQ1vO1O2!t<,!t`%|Q!u~720O3!si-!uG7w!sn1~!sZ&!sQ$Q!tb%g00DBQ1kO1!uA&Db!s4$g00EBS2!yG$!s+-g00E`S23Q10f6O2f6g00F>S24Q10O1O4f2Q!sC%4O2O4f1!sb'!sF%f3!sD&5O2O4O4g00F\!s@$g00G:S25g00G^S26!s;'HIS27g00HhS28Q28g00IHS29g00PXS2:Q!sQ&Q27Q!sG$Q!sB$JLS2;!sB:K0S2<!uA%K[S2=!v9$JO2S2>g00Q<S2?g00NJS2@!sA$!#E>%2S2A!u$$LeS2BO7Q!t/9Q!t&$Q2Ag00QcS2CQ!t0&?O2S2DO4Q2BO7O7g00MES2EQ28O1Q25!sr95!u::Ih!sV9!ta@Dg00L>S2FQ2>!tV'6S2GQ!tT+!se@@!vR%NmS2H!v1+IQ2Fg00MgS2J!sF%ORS2K!t>%!sZ%Q19!{9$2AO3!tE'8Q!upC:!uWV>Q2?!tB'8O2S2L!t>&!s^BLQ2CQ!wb-Q!w]XQ!vhJg00P5S2M!tI$!s+%J!s+$I!yA';O2S2NO3Q!vg37Q!wA'1O2!}{%!sM$F!si'!sV12H!sV1Q2L!wI8!v;CFQ2A!s]+!s$%g00RJ!s],9O2g00Rlf0f2!#;p$S^S2Og00T>S2PO2Q1AQ!s6%^f0f2O2Q2PO3dg00U!u0$1Jf1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!#OV$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9!t]$!s%2!#<<&1!#<<$1!#=Z'Vg00Ui!#>}$S2Q!#A{%4!#EE'f7O2S2Rf3!#An-!st'!sh$Mf!#SM%2Q!sf'!#Fq+!#MV%2RO!#Fb&!s~'8O2f4!s{/!tG%!#NJ+!s+8124!s+$5!s+$6!s+$7!s+$8!s+$9f0f=fDf5fQf<fCf3fBf2fIO:i2:7__arith!w@$:i2;2H0!s2$;i2<2H5!s2$<i2=3H1!s?%=i2>3H1!s@%>i2?2r2!s2$?i2@2q!s2%@i2A3H18!s3$Ai2B3H17!s3$Bi2C3H16!s3$C!sk'D3H14!s3$Di2E2r1!s2$Ei2F2q!s2%Fi2G3H13!s3$Gi2H3H1!t:%Hi2I3H1!sM%I!tr'J2H9!s2$Ji2K2r!u2%Ki2L2q!s2%Li2M2H!tp%Mi2N2H!to%Ni2O2H!tn%O!s+$<i2P2H!tm%Pi2Q1r!s1$Qi2R1q!s1$Ri2S2H!tj%Si2T2H!ti%Ti2U2H!th%U!s+$;i2V1H!s1$VQ1<g00\Jf0O1O6O8Q12f!#;g$^4S2S!s=%Q12Q1=O1Q2S!s-$O6i2W1v!{<$Wo").
Qed.

Lemma gcc_sext_low32 : forall v, (Z.lxor v 2147483648 - 2147483648) mod 4294967296 = v mod 4294967296.
Proof. intros v. rewrite zb_lxor_b31. Z.div_mod_to_equations. lia. Qed.

Lemma gcc_sext_low6 : forall v, Z.land (Z.lxor v 2147483648 - 2147483648) 63 = Z.land v 63.
Proof.
  intros v. change 63 with (2^6 - 1). rewrite !zb_land_mask by lia. rewrite zb_lxor_b31.
  change (2^6) with 64. Z.div_mod_to_equations. lia.
Qed.

Lemma gcc_sext_small : forall v, 0 <= v < 2147483648 ->
  Z.land (Z.lxor v 2147483648 - 2147483648) 18446744073709551615 = v.
Proof.
  intros v Hv. rewrite zb_lxor_b31, (Z.div_small v) by lia. change (0 mod 2) with 0.
  rewrite land_W64. rewrite Z.mod_small; lia.
Qed.

Lemma shiftr_mod32_bound : forall x k, 0 < k -> 0 <= Z.shiftr (x mod 4294967296) k < 2147483648.
Proof.
  intros x k Hk. pose proof (Z.mod_pos_bound x 4294967296 ltac:(lia)) as Hr.
  rewrite Z.shiftr_div_pow2 by lia. split. { apply Z.div_pos; lia. }
  apply Z.div_lt_upper_bound; [lia|]. apply Z.lt_le_trans with 4294967296; [lia|].
  assert (2^1 <= 2^k) by (apply Z.pow_le_mono_r; lia). change (2^1) with 2 in *. lia.
Qed.

Lemma lxor31_sub_small : forall v, 0 <= v < 2147483648 -> Z.lxor v 2147483648 - 2147483648 = v.
Proof. intros v Hv. rewrite zb_lxor_b31, (Z.div_small v) by lia. change (0 mod 2) with 0. lia. Qed.

Ltac fix32 :=
  repeat first
  [ rewrite walk_srliw by (first [lia | zrange_nonneg])
  | match goal with
    | |- context [Z.lxor (Z.shiftr (?x mod 4294967296) ?k) 2147483648 - 2147483648] =>
        rewrite (lxor31_sub_small (Z.shiftr (x mod 4294967296) k)) by (apply shiftr_mod32_bound; lia)
    | |- context [Z.land (Z.lxor (Z.shiftr (?x mod 4294967296) ?k) 2147483648 - 2147483648) 18446744073709551615] =>
        rewrite (gcc_sext_small (Z.shiftr (x mod 4294967296) k)) by (apply shiftr_mod32_bound; lia)
    end ].
Ltac wstep := zstep; fix32.


Lemma clz32_mirror_range : forall r, 0 <= clz32_mirror r < 18446744073709551616.
Proof. intros r. unfold clz32_mirror. cbv zeta. unfold srliw at 1. apply sext32_range. Qed.

Lemma land63_mod : forall x, Z.land x 63 = x mod 64.
Proof. intros. change 63 with (2^6 - 1). rewrite zb_land_mask by lia. reflexivity. Qed.

Lemma land63_congr32 : forall x y, x mod 4294967296 = y mod 4294967296 -> Z.land x 63 = Z.land y 63.
Proof.
  intros x y H. rewrite !land63_mod.
  rewrite <- (Z.mod_mod_divide x 4294967296 64), <- (Z.mod_mod_divide y 4294967296 64) by (exists 67108864; reflexivity).
  now rewrite H.
Qed.

Lemma land63_sext32 : forall x, Z.land (sext32 x) 63 = Z.land x 63.
Proof. intros. apply land63_congr32. apply sext32_low. Qed.

Lemma land63_zext32 : forall x, Z.land (zext32 x) 63 = Z.land x 63.
Proof. intros. apply land63_congr32. rewrite zext32_eq. apply Z.mod_mod. lia. Qed.

Lemma land63_gcc : forall x,
  Z.land (Z.land (Z.lxor x 2147483648 - 2147483648) 18446744073709551615) 63 = Z.land x 63.
Proof.
  intros. apply land63_congr32. rewrite land_W64. change (2^64) with 18446744073709551616.
  rewrite Z.mod_mod_divide by (exists 4294967296; reflexivity).
  apply gcc_sext_low32.
Qed.

Lemma landM32_gcc : forall x,
  Z.land (Z.land (Z.lxor x 2147483648 - 2147483648) 18446744073709551615) 4294967295 = zext32 (sext32 x).
Proof.
  intros. rewrite zext32_sext32. change 4294967295 with (2^32 - 1). rewrite zb_land_mask, land_W64 by lia.
  change (2^32) with 4294967296. change (2^64) with 18446744073709551616.
  rewrite Z.mod_mod_divide by (exists 4294967296; reflexivity).
  apply gcc_sext_low32.
Qed.

Lemma land63_not_congr : forall x y, 0 <= x < 18446744073709551616 -> 0 <= y < 18446744073709551616 ->
  x mod 4294967296 = y mod 4294967296 ->
  Z.land (Z.lxor x 18446744073709551615) 63 = Z.land (Z.lxor y 18446744073709551615) 63.
Proof.
  ltac2:(KReplay.run1z (kr_t_SFW1_lemmas ()) [] "##sLp%1p%2p%3p'2g0000S10Q10g007]S11g0088S12g006<S13f1O2S14g007AS15f1g002FS16g002dS17Q!s%~!s%~!s%%g003IS18O1O1S19O1S1:O1!s4%;!s/%!s$QS1<!sKE!s$CS1=O2O2S1>Q1>g003nS1?!wj%0lS1@f3Q16Q1<O1S1AO2Q1@f2Q1AO2O3g000NS1B!sT%1LS1CQ!wr$NmS1DQ!s%~!s%~!s%$!wj&E!vA'FO1!s$~!s$<S1Gf4O2S1HQ10Q!w]'__S1If0!w]$FO1S1JO2S1KQ1Ig00[OS1Lf4Q1GO2S1MQ1JO2O3i201zpB0120Q!wv$Q1CQ1Gf3O2S1N!t'+Q1I!s?&5O2S1O!sd$Q1KO3!sb%g00`=Q1HQ1Ng005BS1P!s4$AO2g005c!sl'AQ13O3S1QO1S1R!s<'Og001iS1Sg004HS1TQ1Ag004eS1UQ1O!yk%2Q1@!s3,O3pB1000g006ZS1V!s@'Q15Q13!s1$S1WQ11Q12!s7$@!u6&6O2S1X!sG&Y!sW&Y!s|&!sz+8TS1ZQ!sN&!sI$!u0$2S1[!sz$!s7%!sz'7O2S1\!sz&]O2!tB$]!sW$!sz-9;S1^Q!sN&Q1Q!ut'U!sl&8O2S1_!sD&3!uW-9aS1`Q!sA+!s_+!tM'9O2S1a!sD&a!s_'!t#$!s<'!sT-:O2S1b!s>,PQ!s4+!wW+!sO$;O2S1cQ1SQ!wW$!sv$c!wR/c!wR2Q1V!s;'Q!wB8<O2S1d!vF&e!vw&e!wB0Q1ZQ!sI&Q!w28=O2S1f!sj&g!w2&g!w20Q1^Q!sI&!w,6>O2S1h!w,3Q1`Q!s<+!w$4?O2S1i!sD&i!w$0i!w$5@O2!v}-fB!v|1fC!vq/fC!vp,!s2+!vo-!s:&!vn2fD!uw&j!vc&j!vc3!sH&!vb2fE!s^&k!vW&k!vW3!sH&!vV/fF!vK6!s;+!vJ,fG!s9$fG!v>-!s:&!sG&H!v5/H!v52I!v50I!v5-I!v56I!v58J!uU&l!v5&l!v54J!v58K!s^&m!v5&m!v54K!v55L!v57L!v55M!v5%M!v5/M!v5/N!s3'f5g00:GS1ng00:aS1og00;GS1p!#5&&!ui$eS1qO1!uo+f0O2S1rQ15f0!sK&f=Q!sI18!v/$f8!sF'E!sF2!zq$5f@!sF'M!sF2H!sF%H!tS+0!s%>g00;hS1sg00<HS1tg00=4S1ug00=`S1v!sI%>IS1w!s1%?2S1xQ!s%:g00?QS1y!#;=$zO1S1{O1S1|O1S1}O1S1~O1S20O1S21O1S22O2S23Q!t6'@0S24!s1&Y!s-%A:!#=_$2S25Q!tS$Q2!s4$6O!s^&!s<&1}O2S27!s:&!sm$Q!sY+1zO2S28O3S29!sH:xQ!u-$2S2:O3!s;'yO2S2;O3!s$'g00AXS2<!u$+BD!s-&m!sV$AO2Q2;O3S2=!t5<22!t5%>!u7+!ux'Q26!s\:~O2S2?!uh3|O2!s71{O2S2@Q28!u$,!u+&CVS2!x}&sQ1tQ1u!t8323O3S2B!tX<27!t~,8!s/':Q!v</Q!v7'Q!uu,>!s/'B!ty020!u2+2?!s/'!x'42@O3Q29!uD1Q!u?%g00DBS2CQ1tO1!u\&DbS2D!s7$g00EBS2E!so$!s+,g00E`S2FQ10f8O2f4g00F>S2GQ10O1O4f2!sT'!sI$:O2f6Q!sD+O4f1!st/!sL&9O2f5!sL,f3!s>&7O2O4O!t1$\S2H!sE$g00G:S2Ig00G^S2J!s;'HIS2Kg00HhS2LQ2Lg00IHS2MQ2IQ!sL&Q2KQ!sB$Q2Mg00Ih!s?:JLS2N!sB:K0S2O!u~%K[S2PQ!zs&S2Qg00L>S2RQ!s<&3O2S2S!u5$LeS2TO7O6S2Ug00MES2VQ2LO1Q!t79Q!t2'NJS2W!st$9O2S2XQ2Rg00MgS2!~<&ORS2Z!vh$QQ!sP&7Q1D!s+$!#I5$2[O1O2O3!sE1!sB$O2S2\O3O4Q!tl$8Q!td+!vR8!s=<UQ!uEG!tO'D!#4>']Q2RQ!u@$Q!u;3DQ19!u-02[O2S2^!t|Mg00PXS2_!t_9!tv@Sg00Q<S2`!vR-!u%&a!tM&!shBag00QcS2bQ2Q!u#'7!v}~!x{%P5S2c!tN$!z@%GO2S2dQ2XO3!w0=:!w'%a!xvO!vsXQ!vn,8O2S2e!t>&S2f!saBeQ!vg~!vg4Q!vb&dQ2]!vW?E!vW%e!vWO!tE@^!t:$\!yx+!tzHe!s[$!zU'O8!s$/g00RJ!sc,MO2S2gg00Rlf0f2Q1ng00S^S2hg00T>S2iO2Q1?Q!s6%^f0f2O2Q2iO3dg00UJ!ul$3f1O3O4S2ji214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!#Sf$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;i2<4__x9!s4$<i2=5__x10!s5$=!uA$!s%>Qg00Ui!#FA$S2k!#I+%4!#I+'!#:w$!#Ht+S2lQ2l!#Dq+3O2S2mQ15f!#FI'!sl'Q1\!sm,;O2f5!#Ic-!sg'4!#EZ$4!sd5_!sd,<!tS1!tt&:f;O3!s2&7f8!sD'!s+J124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=f0f6f=fDfKf5f<fTfUfCfJf;fBf2fIf1fPfQOAi2>7__arith!y,$>i2?2H1!s2$?i2@2H6!s2$@i2A3H1!s?%Ai2B3H1!s@%Bi2C2r2!s2$Ci2D2q!s2%Di2E3H19!s3$Ei2F3H18!s3$Fi2G3H17!s3$G!sk'H3H15!s3$Hi2I2r!t9%Ii2J2q!s2%Ji2K3H14!s3$Ki2L3H13!s3$Li2M3H1!tG%M!tr'N3H10!s3$Ni2O2r!s2%Oi2P2q!s2%Pi2Q2H!tq%Qi2R2H!tp%Ri2S2H!to%S!s+$@i2T2H!tn%Ti2U1r!s1$Ui2V1q!s1$Vi2W2H!tk%Wi2X2H!tj%Xi2Y2H!ti%Y!s+$?i2Z2H!tP%ZO3Q1Lf3Q1GO2g00ajS2nf3g00cNS2o!zm&S2pQ2m!#Py&!s7$q!#Q/+5!zS&!yP/S2rQ2o!sA&S2s!{,&5O2Q!sa/7!sa8tg00d?Q16!#@E-u!s6$;O1S2vO2S2w!#^+%2uO2S2x!sz&2vO!#^E%g00dgQ2u!s9$S2y!t3'S2z!s/'{!s['!si$|g00eDS2}g00e`!s`%f1O3pB0000i2[2HapB012[S2~Q2|Q2}!sf'y!u8-12[S30f1Q1nQ1oQ!#Qu$2u!}l%xeO1S31Q2zQ10Q!#H:%Q!#H1%!#Fd%1O2Q!#F[%!#<_R!#<#H!#>K$=O2!#</5!t#^g00fDQ!#?T'2u!yg$fg!w{$!#;[+7O8Q2gQ2j!z>$!|h%!z\%!#8=$4S3!#Si$1Q!#U-'=!#N#$1Q14Q15f1!w8$!w:04S33f0f9f7O!ss%>i2\6__sat!t1%\i2]!s6%!{_%]!s<'^!s<%!s\%^i2_!s6%!|K%_O2O6Q1MQ2nf4Q2pQ2rQ2sQ2tQ2wQ2{Q2~Q30Q!x?%32Q!tR$:f8!tR'!t2%!t>/!t4%!t&,i2`1H!un$`i2a2Hy!s2$ai2b2Hx!s2$bi2c1!s=%ci2d1!s<%do").
Qed.

Lemma shl48_congr : forall x y, x mod 4294967296 = y mod 4294967296 ->
  Z.land (Z.shiftl x 48) 18446744073709551615 = Z.land (Z.shiftl y 48) 18446744073709551615.
Proof.
  intros x y H. rewrite !land_W64, !Z.shiftl_mul_pow2 by lia.
  change (2^64) with (65536 * 2^48). rewrite !Z.mul_mod_distr_r by lia. f_equal.
  rewrite <- (Z.mod_mod_divide x 4294967296 65536), <- (Z.mod_mod_divide y 4294967296 65536) by (exists 65536; reflexivity).
  now rewrite H.
Qed.

Lemma shl48_sext32 : forall x,
  Z.land (Z.shiftl (sext32 x) 48) 18446744073709551615 = Z.land (Z.shiftl x 48) 18446744073709551615.
Proof. intros. apply shl48_congr. apply sext32_low. Qed.

Lemma srai63_word : forall x, 0 <= x < 18446744073709551616 ->
  Z_to_bv 64 (Z.shiftr (bv_signed (Z_to_bv 64 x)) 63) = Z_to_bv 64 (if 9223372036854775808 <=? x then 18446744073709551615 else 0).
Proof.
  ltac2:(KReplay.run1z (kr_t_SFW1_lemmas ()) [] "#$,Up%1p%2p%3p'2g0000S10g007]S11g0088S12g006<S13f0O2S14g007AS15f0g002FS16g002dS17Q!s%~!s%~!s%%g003IS18O1O1S19O1!s$%S1:!s1'!s$~!s$2S1;!s,%<O2O2S1=g000NS1>Q!wd$S^S1?!s1%gES1@g00gbg00fgS1AQ1:O1S1Bg00hLS1CQ1Bf1O2S1DO2S1Eg00dgS1FQ16!un$!uf&GQ!x5$NmS1HQ!s%0!sG&I!th'JO1S1KO2S1LO2Q!sw$1LS1MQ1EQ1FQ!sp$!tR&NO2S1OO2n010!s#$20000!u/%3nS1Pg00i2Q1BO1S1QQ!tz$g00iUS1Rf0Q1KO2O2!s=%Q!ug'j5S1S!t1$;O1S1Tf!sI$6Q!u,3!s%~!s%gJO1!s$~!s$<S1UQ13!wV-10!~3$VO3i201zpB0120Q!z#$f1Q10Q1PQ!wa'Q1R!wM%Q1@f0Q1LO2f0Q1Mf0Q!xT7!x+&VO3!s|%g00jRf1Q1TO2g00k5S1WQ15!s8&S1XQ1@!s3&O2Q1@f2!s2$!tA$!sO$3!s6&!t`6f1f5Q1Mf5Q1<!tX21!y^6Q1SQ1Tf5O2S1YQ!v28O3f1Q15f4!tl&Zg00kX!s\+[!tb$2!s6&Q1YO2S1\!s~&6O2S1]!u/'!sK$7O2S1^!u22f9!tj$S1_O2S1`!tp/f1!te9S1a!th%!s|$8O2S1bg00l;S1c!t+'!so+UO2O3p-!}$&DBS1dg00<HS1eO1g00DbS1fQ!s3&E`S1g!tH$O2S1hg00F\S1iQ10!sE$G:S1jg00G^S1k!s;'HIS1lg00HhS1mQ1mg00IHS1ng00JLS1oQ!sQ&Q1lQ!sG$Q!sB$K0S1p!tc%K[S1q!wX$!w+$rg00Q<S1sg00NJS1t!sA$!u]$uO4g00LeS1vO7S1wg00MES1xQ1mO1Q1j!t:7Q!tQ9Q!tL$Q1ug00QcS1yQ1rO4Q!t#%zQ!sz&g00lZS1{!sh7f3O6S1|O8O8g00RJ!sJ,nO2S1}g00Rlf0f2g00:GS1~Q1?g00T>S20!{%&!s6$^f0f2O2Q20O3dg00UJ!tg$3f1O3O4S21i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!}$$4i254__p!s4%5!xw%!yP&0O2S22Q1Xf3pB1000!s++124!s+$!#=v$UiS23f:f1f5O4S24i267__arith!t@$6O2i272l0!t2$7f!y-%5cS25Q1bO1S26Q!#:U&4eS27f9Q1LO2S28!#3d1f0!}Z,3O2S29!#3?&S2:!sj%Q13Q2:Q1~Q1QQ29O2Q28g00m>!s{$g00d?S2;Q1G!|e$Q15Q13Q1GO2S2<!un$3!|~%2=!sB'LO2!uo%S2>!s/%!sN'!s\$?g00eDS2@g00e`S2A!t&%f1!ti$000i282Ha!tu$8Q2?Q2@!sf'!t$+!vk$8f1Q1~g00:aS2Bg00;GS2C!t7'O2Q2<eO1S2DQ2>!wn'd!}P$Q!}X&Q1hQ!}D&!{S<!zy+!sH:g00PXS2E!|9V!}Z%!w^$FQ1sQ1u!|?'2GQ1|O7!tI+!t,:2G!}CCQ1yg00fDS2H!tA-!wN$IQ1A!#;z$3!tE&O7O8O8Q1}Q21!|&%!{v%!{m%!{e%!{]15f!#3k$Q1!#6<$3f1O2S2J!#?#$!s:'2O2S2KQ15f2!x2$!x4-!|,4Q15f=Q1<O2f=f8f<O4!{y%i296__sat!tb%9i2:!s6%0!s6$:!s<%O3O6Q1_g00maS2Lf9Q1K!xc3g00F>!vP&!xj'!vc?!wb&!vX%KO2!vK&!vE;Q2=f!tb%6S2MO3O6i2;1n!vV$;f0O1i2<1bi2=1ri2>1ln11212<12=01021112>1112;!si$<!s+$=!sc$>f0O1Q25Q1ZO1Q1[Q1\Q!#;W+!#;M2Q1Mf9!vf$S2N!}X&OO2S2PQ!#;4&bg00nJQ2OQ1U!~j&27Q2N!wj$!#3O&0g000lS2Q!#?w%Q2Q!sU$!sr$R!#?m,5BS2S!sd$TO2!tu$P!sj$TQ13O3S2TO1!s9'Mf:!th&Ug001iS2Vg004HS2WQ1T!tS$U!#@A&2Q!s3,O!#6U%g006ZS2X!s@'!#4#&TO2S2Y!z6+!ty$Mf;!t:&Z!sG&[!sW%2[!s|&!sz+8TS2\Q!sN&!sz$!u2$!{/%!s4$!sw%<!sw&]!sw&^O2Q12Q2^!sT$!sw-9;S2_Q!sN&Q2T!uv&27Q1M!{K&S2`!t=&3!uT-9aS2aQ!sA'!s_,!tM$>!s_&b!sD&b!s_'!vW$!s<&!sT+?!sT$!s;,Sf1!x6&!wh+O!wh&cO1S2d!s<%f2Q2VQ2WQ1OQ27f2!sZ$!wU$!s2+!tE,X!s:&!wN'!y2$e!wN/f!s<'f!wC&f!sk&!si'\!sH&!si$O!#5k%g!w@'OQ2Qf4!si&h!w5&h!w50Q2_!sH&Q2c!w/+f5!s|&!v|+Q2a!s;'!sN,Qf6!s9$f6!vj-!s:&!sG&7!s3,S!{g'Q!vL'Q1U!vM/!|/,iO2Q2R!vJ0!sc,!v@/R!v6&R!v63!sU,!v+/R!uz&R!uz3!sU,!uS+i!ut1!sH6RQ1U!sH,i!s:'0f5Q1~Q2BQ!#<D%!xq&eeS2jO1!t]$4!#8R%!sA$f=Q!s?+2Q13f8O2S2kQ15f8!sI'E!sy1!~C&Ye!s]/@!v'$f@!sE+!#?e$NO2Q!#?Z+!s4$e!u'%S2l!u4'?Q2@Q!#?:%N!#?:+!#?46O!#?40Q2DQ2l!#:x&!s%3g00;hS2mQ1eg00=4S2ng00=`S2o!sD%>IS2!#HN%?2S2qQ!s%-g00?QS2r!#P>%2sO1S2tO1S2uO2S2vQ!sk'@0S2w!s1&YS2x!s1%A:!#V0$2S2yQ!t3$Q2sO2S2zO3!s6'qQ!t,$2S2{O3O3Q2n!s{%!sF'rO2S2|!s:1q!s%4uO1S2}O1S2~O1S30O1S31O1S32O1S33O2S34!sj1~O2S35Q!tD%!tF&|g00omg010Y!v[$!#X?$g011:!sZ$x!s<$TO2Q18!s4'UO2O4!u-531O2S36!s:'w!s+$yQ35O3Q2v!u`2!uU733O1S37O1O2!se-4!t|2AXS38!wL+BDS39!s1&mS3:!t}+2|O3S3;!t5'z!t8'tO2O3O3g00CVS3<O2!s$%Q!sz'Q!sZ,!uL%0O2!s@'5!sk'}!sk%O3Q!sh$3!sj&!z1$!u[,!tg$Q!tb&<O2S3=Q36O3!sE1=!v@%!s4+2|!ug-!tW/7!v5/!s:&2!tW%!u4,2{!sg$Q!uP'!#B0&!sL$!#RK,BS3>!sh$!#Jv$gQ10f4O2f2!s2&6O2O4f1!sF05O2f3!s2&7!xr$4!#HaB!#H:V!#CK%!#RY$!#`0%2S3?!#CS'!sc?3?Q1yQ!#Gh$2IQ1BO3S3@!#G['!#J?A!#JV<IhS3A!uBU3@g00L>S3BQ2F!tT'6S3C!tW,!#K=EUO2Q3Bg00MgS3D!{T%ORS3E!t1%!vJ'IO2O3Q3?!#JC+8!ufC!#Ks^Q!vvdQ!u~L!uW%9O2S3FQ3BQ!u|$Q!uw37!#4n&O1!v%$1u!v%e!ziMH!#gv+O2S3G!znIGQ!#Yu-!vh]!z[V1rQ!zV1!wSHg00P5!w[-H!}X+H!zn'<O2S3IO3!wp31rQ3FO3Q3G!w^N!u9C1sQ3H!w2+!xRY!#]z89O6!x'BH!{m$I!x'6!|LB3BQ!#5#'O8!s$1!#U'@i2?4__x2!s4$?i2@4__x!sB%@i2A4__x!#UO$Ai2B4__x5!s4$Bi2C4__x6!s4$Ci2D4__x7!s4$D!#V#0!s%51Q2J!#hx%!#E-%cQ2!#E[%S3J!#H#4f8O2f3!#Gr,11Q!#VT'!si%!s]'f7!s\,9O2f4!s\2!#Ei&!#E5%T!tG+!#QX+8!#MN$!sm&T!sm$:!sm/bQ11f>Q15!#Sm%O!#b`$0f8f9O!#a62!s+G!#XS&?!s+$@!s+$A!s+$B!s+$C!s+$D!#Xw+2Q13fUO2f8f?fEfFfUf7f>f6f=f5fDf4fKfLfTO@!#Y7&E7!#Y7$5!s7$Ei2F!s7&!#YY$F!s='G2H!#Wg$Gi2H2H!sU%Hi2I3H1!s?%Ii2J2r!y_%Ji2K2q!s2%Ki2L3H13!s3$Li2M3H1!z#%Mi2N3H1!sM%N!sk'O2H9!s2$Oi2P2r!t'%Pi2Q2q!s2%Qi2R2H8!s2$Ri2S2H7!s2$Si2T2H6!s2$T!tn'U2H!u@%U!s+$=i2V1q!s1$Vi2W2H!te%Wi2X2H!td%Xi2Y2H!tc%Y!s+$Gi2Z1H!s1$ZQ2OQ2LQ2NQ1KQ!#Zi$!#X>%!#Z%%6Q!#m6'2PQ29!#m-&!#bEU!#6i:w!#6?-!saQz!sa/|!#`hQ22!{z-X!s2+!#iO<Q2!#`7%O2i2[2n!#N0$[f0O1!#]xK;!sTKQ1Eg011[!#vL%!w4T!#@0`!#7A+S3K!w%+3K!w#C!si$=!#5P/<O!#d;-124f0f2f1O2!vj'O6g013>Q1BQ1DO2g013fQ1DO1O6i2\2Hx!t%$\i2]1!s1%]o").
Qed.

Lemma half_land : forall x, 0 <= x -> Z.land (Z.shiftr x 1) 2147483647 = Z.shiftr (x mod 4294967296) 1.
Proof.
  intros x Hx. change 2147483647 with (2^31 - 1). rewrite zb_land_mask, !Z.shiftr_div_pow2 by lia.
  change (2^31) with 2147483648. change (2^1) with 2. Z.div_mod_to_equations. lia.
Qed.

Ltac name_as_by_tac X e tac :=
  set (X := e) in *;
  let RX := fresh "R" X in
  assert (RX : 0 <= X < 18446744073709551616) by (subst X; tac).
Tactic Notation "name_as_by" ident(X) constr(e) tactic3(tac) := name_as_by_tac X e tac.


Lemma sext32_cases : forall u, 0 <= sext32 u < 2147483648 \/ 18446744071562067968 <= sext32 u < 18446744073709551616.
Proof. intros u. rewrite sext32_eq. Z.div_mod_to_equations. lia. Qed.

Lemma shiftr_const : forall x k c, 0 <= k -> c * 2^k <= x < (c + 1) * 2^k -> Z.shiftr x k = c.
Proof.
  intros x k c Hk Hx. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk).
  apply Z.le_antisymm.
  - apply Z.lt_succ_r. apply Z.div_lt_upper_bound; [lia|]. rewrite Z.mul_comm. lia.
  - apply Z.div_le_lower_bound; [lia|]. rewrite Z.mul_comm. lia.
Qed.

Lemma land_signmask_shl : forall x, 0 <= x < 18446744073709551616 ->
  Z.land x 18446744071562067968 = Z.shiftl (Z.shiftr x 31) 31.
Proof.
  intros x Hx. change 18446744071562067968 with (Z.shiftl (Z.ones 33) 31).
  apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec.
  destruct (Z.lt_ge_cases i 31).
  - rewrite !Z.shiftl_spec_low by lia. apply Bool.andb_false_r.
  - rewrite !Z.shiftl_spec_high, Z.shiftr_spec by lia. replace (i - 31 + 31) with i by lia.
    destruct (Z.lt_ge_cases i 64).
    + rewrite Z.ones_spec_low by lia. apply Bool.andb_true_r.
    + rewrite Z.ones_spec_high by lia. rewrite Bool.andb_false_r. symmetry.
      destruct (Z.eq_dec x 0) as [->|]; [apply Z.bits_0|].
      apply Z.bits_above_log2; [lia|]. apply Z.lt_le_trans with 64; [|lia].
      apply Z.log2_lt_pow2; [lia|]. change (2^64) with 18446744073709551616. lia.
Qed.

Lemma land_signmask : forall x, 0 <= x < 18446744073709551616 ->
  Z.land x 18446744071562067968 = x - x mod 2147483648.
Proof.
  intros x Hx. rewrite land_signmask_shl, zb_shr_shl by lia. reflexivity.
Qed.

Lemma srai63_var : forall a : bv 64,
  Z_to_bv 64 (Z.shiftr (bv_signed a) 63) = Z_to_bv 64 (if 9223372036854775808 <=? bv_unsigned a then 18446744073709551615 else 0).
Proof.
  intros a. rewrite <- srai63_word by (pose proof (zr_word a) as H; unfold inr64 in H; change (2^64) with 18446744073709551616 in H; lia).
  rewrite Z_to_bv_bv_unsigned. reflexivity.
Qed.

Lemma signhi_pos : forall x, 0 <= x < 2147483648 ->
  Z.land (Z.shiftl (Z.land x 18446744071562067968) 32) 18446744073709551615 = 0.
Proof.
  intros x Hx. rewrite land_signmask, Z.mod_small by lia. rewrite Z.sub_diag. reflexivity.
Qed.

Lemma signhi_neg : forall x, 18446744071562067968 <= x < 18446744073709551616 ->
  Z.land (Z.shiftl (Z.land x 18446744071562067968) 32) 18446744073709551615 = 9223372036854775808.
Proof.
  intros x Hx. rewrite land_signmask by lia.
  replace (x - x mod 2147483648) with 18446744071562067968 by (Z.div_mod_to_equations; lia).
  reflexivity.
Qed.

Lemma negabs_model : forall x, 0 <= x < 18446744073709551616 ->
  Z.land (Z.lxor x 18446744073709551615 - 18446744073709551615) 18446744073709551615 = (18446744073709551616 - x) mod 18446744073709551616.
Proof.
  ltac2:(KReplay.run1z (kr_t_SFW1_lemmas ()) [] "##Zpp%1p%2p'2g0000S10g007]S11g0088S12g006<S13f0O2g007AS14f0g002FS15g002dS16Q!s%~!s%~!s%%g003IS17O1O1S18O1!s$%S19!s1'!s$~!s$6S1:O2O2S1;g000NS1<Q!w^$1LS1=Q!w;$NmS1>Q!s%~!s%~!s%$7!u}E!s$~!w'$?f1O2S1@!v{%3nS1A!s1%__S1BQ1=f0Q1?O2!s'$g000lS1CQ1=Q1:f2O2Q1:O2S1DO3i201zpB0120Q!wr$Q!sN&@!sa$S1Eg00dgQ15!z-$!y~&F!s6$9O1S1GO2S1HO2!sa$AQ10f0Q1DO3!sz%g005BS1IQ1E!tB$g005c!sN%Q1:Q13O3S1JO1S1K!s<'=!s%$?!tu%!tQ$Lg001iS1Mg004HS1NQ1:g004eS1OQ1L!t#$O2!u/$!s3'O3pB1000g006ZS1P!s@'Q14Q13!uu&QQ11Q12!s7$C!tG,3!tG+R!sO&S!s_&S!t+&!t&+8TS1TQ!sN&!sI$!uJ$2S1U!t&$!s7%!t&-4!t&+V!t&&WO2!tR$W!s_$!t&-9;S1XQ!sN&Q1J!v>'O!st,5!st+Y!sL&3!uo-9aS1ZQ!sA+!sg+!t]-6!sg+[!sL&[!sg'!t7$!s<'!s\17!s\&!sC,I!yq&8!s;+!x=/:f9O2S1\Q1MQ!x'$!t&$\!w~/\!w~2Q1P!s;'Q!wn6:f!vZ$]!vb&^O!wC%^!wf0Q1TQ!sI&Q!wV6:f;O2S1_!sj&`O!wN%`!wN0Q1XQ!sI&!wI4:f<O2S1a!wA3Q1ZQ!s<+!w<2:f=O2S1b!sD&b!w40b!w43:f>!w+,f5g00:GS1cg00:aS1dg00;GS1e!{8'!vJ$eS1fO1Q1;f=Q!s0%!vZ&!wc%4f8!sR+0!s%/g00;hS1gg00<HS1hg00=4S1ig00=`S1j!sI%@0S1k!s1&Y!s-%A:!~u%2S1lg00>IS1m!s@%?2S1nQ!s%'g00?QS1o!#3H$pO1S1qO1S1rO2S1sO3Q!t2$Q!sc$!sX$o!s{%t!s9'oO2S1uO3O3g00AXS1vQ!te'BD!s-&!sP%!vO$uO3S1w!s|4nQ1rO1S1xO1S1yO2!sG1xO2S1z!s:'sQ!uc$Q1l!sF'pO2S1{O3!s$'g00CVS1|!vo%gQ1hQ1i!se-!s/%!sk+tO3!tg$O3Q!u4'Q!tr6yO1!tg,!sc+z!vB3qO2Q!t[,Q!tT%g00DBS1}Q1hO1!tq&DbS1~!s7$g00EBS2!xb$2!xe&E`S21Q10f4O2f2g00F>S22Q10O1O4f1!sN%Q!sI%5O2f3Q!sD+O4g00F\S23!s7$g00G:S24g00G^S25!s;'HIS26g00HhS27Q27g00IHS28g00PXS29Q!sQ&Q26Q!sG$Q!sB$JLS2:!sB:K0S2;!u6%K[S2!#:X$3O2S2=g00Q<S2>g00NJS2?!sA$!#:Z%2S2@!u'$LeS2AO7Q!t/9Q!t&$Q2@g00QcS2BQ!t0&:O2S2CO4Q2AO7O7g00MES2DQ27O1Q24!sr94!u::Ih!sV9!ta@Cg00L>S2EQ2=!tV'6S2FQ!tT+!se>g00P5S2G!sp%Q!v:&>!v:+HO3Q2Eg00MgS2I!sW%ORS2J!sW4!#>J&O2O3Q2@O3!tZ'8Q!v,C9!ulV=Q2>!tL'7O2S2K!t>&S2L!saBKQ2BQ!wz-S2MQ!wxXQ!w'JQ!v~&!s+%!yN%?O2S2NQ!w#%N!w+$Q!w#$Q!vz38!vp%K!vp8!u_CEQ2@!s]+!s$%g00RJ!s],8O2S2Og00Rlf0f2Q1cg00S^S2Pg00T>S2QO2Q1AQ!s6%^f0f2O2Q2QO3dg00U!t{$13f1O3O4S2Ri214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!#Dg$6i274__x4!s4$7i284__x5!s4$8!tR$!s%/!#;$&!{&$SQ14f1!#;''Jg00Ui!#<T$S2T!#?}/4O2!#?z'f6O2f3!#?h-!s|'!sm$4f2!sy'!sk,[!sd,7O2f4!sd/AQ10f4f5!s8'!s+8124!s+$5!s+$6!s+$7!s+$8f0f4f;fBf3f:f2f9f1f@O9i297__arith!vp$9i2:2H0!s2$:i2;2H5!s2$;i2<2r!s>%<i2=2q!s2%=i2>2H8!s2$>i2?2H7!s2$?i2@2H6!s2$@!sh'A2H4!s2$Ai2B1r!s1$Bi2C1q!s1$Ci2D2H3!s2$Di2E2H2!s2$Ei2F2H1!s2$F!th'G1H!s1$GQ1BQ1E!#K^%15GQ1EO1O6g00[Of1!#Kv&ajf1g00d?Q1FQ1GO!#I/'FO2S2U!#D<&!s?-H!#C9&S2V!wJ'2!sY,Wg00eDS2Xg00e`!s|%f1O3pB0000i2H2Ha!yt$HQ2WQ2X!sc'!s}+!w\$Hf1Q1cQ1dQ!#BT%F!y$%UeO1Q2V!y'$!#<h$Q!#<_%!#;~%1O2Q!#;k%!#3d;!#4E,!#5y9!#5AFg00fD!#4$,F!vn$fgQ19O1!#3[+7O8Q2OQ2R!w\$!ws%!x,%!}7%4!sc$;Q11Q!|`+H!#G>+!zz%f0f5f4O!s^%9i2I6__sat!st%Ii2J!s6%!z9%J!s<%O2O6i2K2Hx!t6$Ki2L1!s1%Lo").
Qed.

Lemma negabs_code : forall x, 0 <= x < 18446744073709551616 ->
  Z.lxor 18446744073709551615 x + 1 = 18446744073709551616 - x.
Proof. intros x Hx. rewrite Z.lxor_comm, zb_lxor_ones by lia. lia. Qed.

Lemma sraiw31_word : forall x, 0 <= x < 18446744073709551616 ->
  Z_to_bv 64 (bv_swrap 32 (Z.shiftr (bv_swrap 32 x) 31)) =
  Z_to_bv 64 (Z.land (0 - Z.land (Z.shiftr x 31) 1) 18446744073709551615).
Proof.
  ltac2:(KReplay.run1z (kr_t_SFW1_lemmas ()) [] "#%+3p%1p%2p%3p%4p'2p'3g0000S10g007]S11g0088S12g006<S13f0O2S14g007AS15f0g002FS16g002dS17Q!s%~!s%~!s%%g003IS18O1O1S19O1S1:O1S1;O1S1<O1S1=O1!s$SS1>O1S1?!sPE!s$;S1@!s,%AO1S1BO1S1CO2O2g00nJg016jS1Dg00fgQ!tt%Eg00iUS1FQ1DQ1Ef1O2S1GQ!wl$NmS1HQ!s%,!uc&IO1S1JO1S1KO1S1LO2S1MO2S1Ng00__S1Og001LS1PQ13Q1OQ1Ff1Q!sN%QQ16!so%2S1RO2S1S!s8$H!s%~!s%xKO1!s$SS1TO1S1UO1S1V!sUE!s$=S1WO1S1X!s4$2S1Yg000NS1ZQ!}D$0lS1[Q1Sg00dgS1\!w#$7!x,+]!s6$=!sa%^O2!s[%3nS1_Q10Q1[!xx%Q!y%+2O2!x+$O2Q!sV%[f0!s0$S1`O3i201zpB0120Q!tP$Q1PQ1[g001iS1aQ1M!t>$!{?$bO2!s3$?O1S1cO2Q!s8%0Q!tI&`!tL$[Q!yP/!tJ%S1d!yP,!tW+!tR$eO3!tM5Q1af1!t,&!t7'S1f!t:-[!sO+Q1Ff0!t4$!sW2!t4&!t/4[Q1QQ1]!u10!su0!tR,!sy3S1g!t8>!us,f0O!u[-!tO1g004eS1hQ1fQ1\Q1]!v@&i!t_:f0!t<C!s/$d!uI$!tE=Q1hf1Q!t4<Q1hQ1g!sF&!t=Df0!t<<g005BS1j!uU$bO2g005cS1k!tA'bQ13O3S1lO1S1m!s<'gQ1ag004HS1n!sJ$!t\%b!t2%[!s3,O3pB1000g006ZS1o!s@'Q15!ti$!wk$pQ11Q12!v9'!vg'3!x<4q!s-&r!sg&r!t4&!t2+8TS1sQ!sN&!sI$!u6$2S1t!t2$!s7%!t2-4!sx&u!t5/v!s-&wO2!te$w!sj$!t5-9;S1xQ!sN&Q1l!v5'h!t#,5!u34y!s8&3!v2-9aS1zQ!sA+l!ye66!so4{!s8&{!so'!tG$!s<'!sd17!sd2!sK,jf8!s3&!xD&f9!yn$!x>&f9!sD$O2Q1[!s2+!t?,o!s:&Q!x'1f:!tr&|O!wE%|!s`&!s^'s!sH&Q!wW1f;!s^&}O!w9%}!w90Q1x!sH&!w3/f<!s9&!vp+Q1z!s;+!vj,f=!s9$f=!vN-!s:&!sG&>!v5-!vZ,!v>%S1~!v]/CO2Q!|+,C!|+%20O1S21!s<'!sg'!vA'!x%+22!w%'CQ1hQ2!sv%!w&$!s3,!w'-!s;'!|<'CO2S23!|<9:!t;44!sW&5!sg%25!t/&!wR+Q!sI&!t,$!uA$2S26!w^'C!t,0;!t,47!t,&8O!wy$28!wy3Q!sI&Q20!|/6<!sw49!t[&!x=/Q!s<'2!#6i6=!sj4:!sT&:!|&/!s<'!sd2>!sd2!sK,j!sN'!{:$8!#6;'C!s''!xZ,!sN-9!sN/S2;!xZ1;!wD&!xZ$!s3'!xZ0!s;%Q!xO3!t0-:!t01<!s-&=O!xO%=!s|&!xO-!sI%Q!xD3!sz-;!sz1>!s-&?O!xD%?!xD5>!wX3h!sw0<!sw1@!vU&!xD1@!sj3!tc1=!sj1A!sT&A!xD0!s<&!sd5>!ww5!~9,!sH$?!sH0!}p0!sF$@!sF&S2B!x41B!w%&!x4$!s3'!x40!s;%Q!}]6!t$$A!t$+C!uS&D!x+&D!st&!x+-!sI%Q!}J6!sr$B!sr+E!sr&F!w|&F!w|5E!w83h!so,C!so+G!wt8G!wt6!sb'D!sb+H!sL&H!wl0H!wl0!s\'E!wi10Q1jfF!s:$!#6\,]!#6\%IO!wg&fG!wT']Q1hfG!sk+[!s2+!#:A-!s:%!#6;&]O2S2J!#:L/H!s<&K!wI&K!sk&!wI+!sH&!si$!t\$2!wP']Q1[fI!sf&L!w=&L!#:T3!sH%Q2I!#:T+J!sy&!#:T/J!sN3[f!t[%fK!#:T-!s:%!sG&L!s3,jQ1afT!#4~-!vc+c!vc&MO1S2N!s<'afU!#60%O!vq'c!wu$O!sf$!vr$!s3,!{G0!s;%!vt'cO2S2P!{R1afV!t'&Q!sG&R!w#&R!sw&!{J-Q!su,c!#9y%S!w''c!su&W!su&T!su&U!w6&U!{M5!sI%Q2M!{M-afX!sg&V!t;&!{E1V!sZ3!tC$Y!sZ&W!sD&W!{=0!s<&!sT+Z!wC/!wX'b!s;-!wB/c!t%&X!wB1X!wB/X!wB7!s;%Q!w75d!sx&Y!v@&Z!w7&Z!w75!sI%Q!w+5e!sj&[!sj&\!w+&\!w+5[!w+8!#J`$S2]!w+8]!w+8!#J,$S2^!sD&^!w+0^!w+2h!w+0f5g00:GS2_g00:aS2`g00;GS2a!zY'!vJ$eS2bO1!ud$4Q15f0!sA&f=Q!s?+2Q13f8!vS$f8!sF'EQ2_Q2`Q!sv&!#3r$2Je!sZ/@O2S2cQ15!#9&,dfM!s`1!#9%$23eS2!sc0H!t?%!#5y$O2fUQ!sF1P!sF%P!sF']!sF2X!sF%X!sF'e!tE1!#I6%peS2f!s]/`!s]%`!sH&fmQ!sF1h!sF%h!sh+0!s%Sg00;hS2gg00<HS2hg00=4S2ig00=`S2j!sI%>IS2k!s1%?2S2lQ!s%Ug00?QS2mO1O1S2nO1S2oO1S2pO1S2qO1S2rO1S2sO1S2tO1S2uO1S2vO1S2wO1S2xO1S2yO1S2zO1S2{O1S2|O1S2}O1S2~O2S30Q!t~$Q!ty$Q2yO2S31!s:1wO2S32!s4'vO2S33O3S34O3O3Q2i!s@'mO2S35g00omS36g010YS37!vQ$Jg011:S38!v-%@YS39!s?$6Q1AO1S3:O2S3;Q18Q!s?$g00A:S3<Q1WO1O2S3=O4!t:&!v|&BDS3>!s1&mS3?!st$cO2S3@!t^'!vu;~O1S3!tD$BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO2S3IO3!tB+@0S3JQ10!tr%Q3<!u3$O2S3K!tB&3DO2S3L!sZ'Q!tq$Q!ta,rO2S3MO3Q!sn3?!sn%N!sO'pO2S3OO3!s$%g00AXS3P!s|'5!t,:lQ!yB$2S3QO3S3R!td'GO2S3S!sp&CVS3T!{`$36Q!wf'Q!wa$Q!wI-!#dy~!#dy$>O1!s$b2!y+0Q3L!s/'!v|2!#gJ$3U!vF'}O2S3VO3S3W!sX1!sH+zO2S3X!x6,1Q!wT,Q2iQ35!v\-:!v\'!vV%bO2!vd$!zr1!zT63HO1S3YO1S3ZO1S3[O1S3\O2S3]!sZ03[O2S3^!uS:>!uS%_!sS'EO2S3`!u10!uS'32!u:'!vU05Q3SO3Q!yv,!ym'35!{03?!uX'S3a!uH'nO2S3b!sP96!#orR!s%OB!y9F!s$?!#5&'oO2S3c!u88!#4H$d!sP'qO2S3e!sP3!v%+sO2S3f!sE,!yl2lQ3\O1S3gO2S3hO3S3i!sP1!x3+ZO2S3j!t653SO3S3k!s='X!xS,!y{0xO2S3l!xg-!xe+!s$3Q!~j%O2!x~-h!u533^!tX6`O3S3m!s='l!ys-!|/&!sw6!sc+j!vB3_!zB%!u<0{O2S3n!t[41O3S3oQ!#9v$O!{35!sV3`!wV;3BO2S3pO3S3q!sH'V!vJ-!~G4HQ19O1S3r!~O1C!~O&!#65'8!#4J'!|b3?!sW'S3s!|m0M!s/'LQ3q!wa-!#3F>2lQ3gO1S3tO1S3uO1O1S3vO1S3wO2S3x!s_03vO2S3y!w<4^!w<23AO2S3zQ3W!v{83h!uL0!#:$1dQ!~g/c!uS4!xn+lO3!x7$O!zE3O3!s-&!s2+!tM-I!s/'m!u=4p!tE,!}4;tO2S3{!w9/3e!tP,!ws6a!#5W5dQ3Q!s:,^!t993YO2S3|O3S3}!sH'k!t&3!sQ&!xz$~!u40!t}%uO2S40O3S41!tt1!vH%3!v<'gQ2h!vB-V!s/'nQ3o!x,50!}U6~!sb-!tJ%|O2S42O!{j7!#>i63<!|&$7!s%~1T!#7uC!s$E!#>n2!#;-'^!#3%2K!#4=-!sN+40!#CA+NQ3f!yP6!{w+RQ3j!wv-!tD-Q!xi'FO2S4!#6-6]!yB3!yb$44!tr1_Q!sc%!s:%X!sC1U!|r%!yR/!#5{6!#Ah'z!se342O3!ug$!sc,!tr0!#3P1!{a+!zu$!|E,!u'+42Q3n!st2!yl+!#6P2!#>u~17Q!$%i`!s$$2!#GO~!#GO17Q1U!taF!s$C!{d3!y?+x!{d3_Q45O3S46!zF4]!sQ,!yH+!#PQ&3V!sz-!xY+!x_9!#3M+!va%c!vo3U!}e>!#;P43wO1S47O1S48O1S49O1S4:O2S4;!~86x!~853p!~800!|B6!{W+!}]-!uf,jO3S4<O!~m3Q!t71!#>=$]O2S4=!#9S5@!#<,8!sC%sQ!#EO34=Q!#:o$!v/$47O2!w:0!#Ca4!sO&9O2!t&1a!v3/!xe,`!vY1UQ!#:G-z!vE-O!#5[;!s/&e!tI'8!tr'!#:f+!#ES9!#<$'I!#4C,!yg0!t<,!#4%$tO2S4>O!#4Z4OQ3y!s=6bQ32!s=6{!#;l-!#D'/7!s+$!$4j$4?O1S4@!#S?9X!z}5!#CF72lQ4:O1S4A!s{%!#LA&!wf4!v]&BO2O!}c5!{K-!#91&4<!v]-S!wnC!z\/6Q1@!tP$!#@w-b!s/'!#CQ1s!va&!s:/@Q3z!yc,5Q4>!tM/!#;X+!#BM2d!#BM8!#NV,e!sC4!#;G,1!sC1a!x4&!s:$!v\&A!vv+4>Q3h!te1!tg'!#EW-!#E_/!s69g00DBS4CQ2hO1O!#YY$DbS4D!s7$g00EBS4E!tB$!s+3g00E`S4FQ10f@O2f8g00F>S4GQ10O1O4f4Q!sC%<O2O4f2!sb'!s:$:O2f6!s2&>!z&$4f1!t25!sH&AO2f9Q!t$,5!s>&=!t$$3!sR0;O2f7!s2&?!t$%O4g00F\S4H!sg$g00G:S4Ig00G^S4J!s;'HIS4Kg00HhS4LQ4Lg00IHS4Mg00PXS4NQ!sQ&Q4KQ!sG$Q!sB$JLS4O!sB:K0S4P!vJ%K[S4QQ10!#pV$4Rg00Q<S4Sg00NJS4T!sA$9O2S4U!t~$LeS4VO7Q!t&9Q!s}$Q4Ug00QcS4WQ!t'&cO2S4XO4Q4VO7O7g00MES4YQ4LO1Q4I!sr9I!u5:IhS4Z!sY9!td@Xg00L>S4[Q4R!tY'6S4\Q!tW+!se>g00MgS4]!sp$!v5%!#4e%2S4^!u^'bO2S4_O3Q4[Q!sR$g00ORS4`!tO%!s`-:O1O2O3Q4UO3!t['8Q!v1CN!umVRQ4S!tG&3rO2S4a!t>&!s^BaQ4WQ!w{-Q!wvXQ!v~JQ!vy3!$FO'4!vs$cQ!vv0Q!vq3;!vl%a!vl~!vl34@O2S4d!vlIdQ!{t,]O2S4e!vwd!{jWeQ!{e1!wbJ!w&%IO2S4f!wJ4e!sF'J!wJ%d!wJ~!wJ31HQ4b!};%g!wOIg!wO-CO2S4h!wO~!wO=h!wO2S4i!#46JP5S4j!v#'d!{{6h!v;'7Q1I!#3n&g!w\~!w\47!#5q'k!w\Ik!w\$!wQe!vcI!xt$!vS=4?!vS'k!vS~!vS48O2S4l!vNIl!vN~!vN7!z-%a!#7'8!vY/b!vY'l!vY~!vY4:O2S4m!vYIm!vY$_!~T~!~T=_!~T4n!wGJ^!w<4_Q4fO3Q4m!#;9~!#;92?O2S4o!w/Io!w/jn!zbPU!zb9_Q4cO3Q4o!vL8!|zC[Q!#4w'O8!s$Ag00RJ!su,MO2S4pg00Rlf0f2Q2_g00S^S4qg00T>S4rO2Q1_Q!s6%^f0f2O2Q4rO3dg00UJ!{E$3f1O3O4S4si214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!$Z4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;i2<4__x9!s4$<i2=5__x10!s5$=i2>!s5$!t\%>i2?!s5$!t]%?i2@!s5$!t^%@i2A!s5$!t_%Ai2B!s5$!t`%Bi2C!s5$!ta%Ci2D!s5$!tb%D!vR$!s%S!$49&3!$49$!$7t+Mg00UiS4t!$8t$S4u!$9E&u!$<;'fBO2f5O!$<%,!su':O2S4vQ15f:!sx'!sg,~!sg,CO2f<!sg-2dQ2IQ!tC'!$Ec%<!$Ec'fDO2fB!t?1!$8c'!$8K%0!se+S4w!tA'PQ13fDO!$Um+fEO2S4x!ss3!u4%9!v'%9!sz'!sn'fDQ1aQ4xf;!s\1!u`+!sU1Q1PfD!$'K%!s]$<!t;7C!t;%C!$8S%S4yQ1l!u:-z!tJ&@!$[|'!u|$!u6$!$]0+4yQ!sP'Q1P!st&Q!sG-!sk&f!$OA'!s+~B1124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$Df0f:fAfHfOfGfVfNf]f@fcfdfjfkf9frfUf\f8f?f7fFf6fMf5fTf4f[f3fbf2fif1fpOQi2E7__arithpB212Ei2F2H0!s2$Fi2G2H5!s2$Gi2H3H1!s?%Hi2I3H1!s@%Ii2J3H2!s@%Ji2K3H2!s@%Ki2L3H3!s@%Li2M3H3!s@%Mi2N2r6!s2$Ni2O2q!s2%Oi2P3H38!s3$Pi2Q3H37!s3$Qi2R3H3!sM%R!sk'S3H34!s3$Si2T2r!t+%Ti2U2q!s2%Ui2V3H33!s3$Vi2W3H32!s3$Wi2X3H31!s3$X!tr'Y3H29!s3$Yi2Z2r!t+%Zi2[2q!s2%[i2\3H2!tr%\i2]3H2!tr%]i2^3H2!tr%^!s+$Ki2_3H2!s`%_i2`2r!tY%`i2a2q!s2%ai2b3H2!s3%bi2c3H2!tr%ci2d3H2!tr%d!s+$Ji2e3H1!tr%ei2f2r!sR%fi2g2q!s2%gi2h3H1!tr%hi2i3H1!tr%ii2j3H1!tr%j!s+$Ii2k3H1!tr%ki2l2r!t?%li2m2q!s2%mi2n3H1!tr%ni2o3H1!t:%oi2p3H1!sM%!#:-$Hi2q2H!tq%qi2r2r!xr%ri2s2q!s2%si2t2H!tp%ti2u2H!to%ui2v2H!tn%v!s+$Gi2w2H!tm%wi2x1r!s1$xi2y1q!s1$yi2z2H!tj%zi2{2H!ti%{i2|2H!th%|!s+$Fi2}1H!s1$}Q1Qg00maS4|f1Q1LQ!#bX%Q!#bO%!#`r&Q!#`9%!#AfG!#Pp$LO2!#Ac'pQ4s!t?$!tV%!th%3!$Mk&LO2f!v/%ES4}O3O6Q1FQ1f!$sU$4|!s1%Q!sA'Rg017QQ1QO1O6Q1Gg0192S4~f1!s7%NQ4~Q1M!s3%Yg015GQ1SO1O6O3i2~2HxpB012~i301!s1$30o").
Qed.

Ltac model_reg_w_tac n X mexpr :=
  let w := getreg n in
  lazymatch w with
  | Z_to_bv 64 ?e =>
      replace (Z_to_bv 64 e) with (Z_to_bv 64 mexpr)
        by (rewrite ?srliw_pos by lia; first [ f_equal; zeq | rewrite Z_to_bv_land64; f_equal; zeq ]);
      set (X := mexpr) in *;
      let RX := fresh "R" X in
      assert (RX : 0 <= X < 18446744073709551616) by (subst X; rewrite ?srliw_pos by lia; zrange)
  | _ => fail "model_reg_w: register" n "holds" w
  end.
Tactic Notation "model_reg_w" constr(n) ident(X) constr(mexpr) := model_reg_w_tac n X mexpr.


Lemma clz64_mirror_range : forall x, 0 <= clz64_mirror x < 18446744073709551616.
Proof.
  ltac2:(KReplay.run1z (kr_t_SFW1_lemmas ()) [] "##ZYp%1p%2p'2g0000S10g01:[g004HS11g00__S12g01<@S13Q13Q!s4$=^S14g01?<S15g01@ZS16Q!s%1f0g00iUS17!s0$2FS18g003IS19O1O2O2S1:Q17Q1:Q!s@$2dS1;Q!sC$1S1<!sH%=!sH$=Q18Q1;Q!sF->O1S1?!sK%@!sK$@!sK'!sA$AO1S1B!sF%C!sF$C!sF'!sA$DO1S1E!sF%F!sF$F!sF'!sA$GO1S1HO2O2O1S1IQ12!sK$I!sK$!u7$!u+%NmS1J!s]$!s+~!s+|!vk$!s$~!s$BS1K!wH%L!vu$J!te';!s2~!s2u!vc~!vcES1MO2!z\'LQ1<O2Q1M!vt%N!s;$NQ!|6%!w%-!u7/!uI/!s>~!s>[!~M&OO1!s$~!s$:S1PO2S1Q!vX';!s%7!s>~!s>IGO1S1RO1S1S!uIE!s$eS1TO2S1UO1g007]S1Vg0088S1Wg006<S1Xg01A7S1YQ1UO1S1ZO2g007AS1[Q1Zg00dgS1\Q1<!vu$!u/$]O2S1^O2!sP$0NQ10g004eQ1YQ11!{C$!#9r%Q14Q15Q!#9c41Q17f1!#7C+O2S1_!{e$_Q!#9B&`!s6$`!{u&S1a!s6$aQ!#8u&b!s6$bQ!#8e&c!s6$cQ!#8U+d!|w'd!#8U-!#4r%eQ!}A/e!}A1f!s;$f!}A+PO2Q1T!s|%gQ!v,,!xM+!{W&S1hO1S1iO2S1jO2S1kQ10Q1VQ1WQ1Xf0O2S1lQ1[f0!se1!s%~!s%j!zk~!zk,!s$3S1mO2S1nO2i201zpB0120g01B!vo&Q1kO2Q1[Q1kQ1mO2g01C1Q1gQ1jp-0!zV%DBS1og00<HS1p!{l$DbS1qQ!s3&E`Q10f1O2S1rg00F\S1sQ10!sB$G:S1tg00G^S1u!s;'HIS1vg00HhS1wQ1wg00IHS1xg00PXS1yQ!sQ&Q1vQ!sG$Q!sB$JLS1z!sB:K0S1{!t|%K[S1|!yJ$XO2S1}g00Q<S1~g00NJ!s>$9O2S20O4g00LeS21O7S22g00lZ!t+7f3O6S23O7g00MES24Q1wO1Q22O8g00RJ!sZ,xO2S25g00Rlf0f2g00:GS26g00S^S27g00T>S28!~R$3nQ!s8%^f0f2O2Q28O3dg00U!tr%Xf1O3O4S29i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!xX$4i254__p!s4%5!x@%!|[$lf!~$$!|b$1O2pB1000pB1124!s+$5f0!y+$!#4>K2Q17f2!#4>/2:Q17Q2:!#4>&2;!s6$;!#4>&2<!s6$<!#4>&2=!s6$=!#4>&2>!s6$>!#4>+2?!#3t%2?!#4>42@!#4>-2@!#4>/2A!s;$A!#4>62B!{a$Q2Bf1O3i267__arith!vp$6g00d?S2CQ1<Q1iO2S2D!v9$X!t/$S2E!|X'!sB$F!sB'jO2S2G!vw%S2H!s/'I!sT'!sb$Jg00eDS2Kg00e`S2L!t3%f1O3pB0000i272Ha!x,$7S2MQ2JQ2K!si'j!x#07S2Nf1Q!u#$:ag00;G!t7'O2Q2EeO1S2OQ2HQ1o!}r$Q!}z,F>S2P!{,&!}s%Q!|z9Q!|u$Q!|e%cS2Qg00fD!s9$!}'%<!{E$fgQ1hO1O3S2RO4Q21O7Q25Q29!{+%!zx%!zo%Q2Gf0!w0%i286__sat!sG%8i29!s6%!sF%!sc%8S2SO4g01CR!#4V$Q1mQ2SQ2DQ2IQ2MQ2NQ!u]$!{T'!uc1Q1r!uY,t!uY9!#407Q23!v2A20Q2Q!u}'mO2S2T!uq&O7Q!#3=&!shEg00OR!s4$RQ2TO3!sj'8!v_;!~H%!~@2f1Q1nO2Q1[f1!}y$j!tb$!~H;!yf%!~KL5Q17f5!~K1U!|o$U!~K+V!s6$V!~K+W!s6$W!~K+X!s6$X!~K+Y!s6$Y!~K-Z!~%'Z!~K6[!~K0[!~K1\!s;$\!~K8]O2Q2]f4O3!z3%!yk%!yw/O5O4Q17!yt$i!{5$ma!s3%Q!~d&!sj$!~V+]!#<0%XQ1^!w#'S2^!s/%!}h&!~8&]!~8,!~2%!~/1^!~/1!{-$^!{$4!}`RQ1~!zT'iO2!}DDF!}D'!v763O6i2:2Hr!s6$:!#Bu'Q17g01D>Q1Q!w-$!#5b%_!v7%2_!z:&S2`eQ2`e!s^+g01E\S2af0!xJ%[Q!s2%!sV&ei2;1x!vG$;o").
Qed.

Lemma zb_land_pow2 : forall x k, 0 <= k -> Z.land x (2^k) = 2^k * ((x / 2^k) mod 2).
Proof.
  intros x k Hk. destruct (Z.testbit x k) eqn:Hb.
  - pose proof (proj1 (Z.testbit_true x k Hk) Hb) as Hm. rewrite Hm, Z.mul_1_r.
    apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec k i) as [<-|]; [rewrite Hb; reflexivity | apply Bool.andb_false_r].
  - pose proof (proj1 (Z.testbit_false x k Hk) Hb) as Hm. rewrite Hm, Z.mul_0_r.
    apply zb_land_pow2_bit0; assumption.
Qed.

Lemma signbit63 : forall x, 0 <= x < 18446744073709551616 ->
  Z.land (Z.shiftl (Z.shiftr x 63) 63) 18446744073709551615 = Z.land 9223372036854775808 x.
Proof.
  ltac2:(KReplay.run1z (kr_t_SFW1_lemmas ()) [] "##g$p%1p%2p'2g0000S10g007]S11g0088S12g006<S13f0O2S14g007AS15f0g002FS16g002dS17Q!s%~!s%~!s%%g003IS18O1O1S19O1!s$%S1:!s1'!s$~!s$2S1;!s,%<O2O!w^$NS1=Q!wa$1LS1>f1g000lS1?!s0$dgS1@Q16!u@$!u8&AQ!w_$NmS1BQ!s%0!sG&C!t:'DO1S1EO2S1FO2O2S1G!t8%3nS1H!s1%__S1If0!t1$B!s%~!s%uDO1!s$~!s$<S1JO2Q1I!vP$;O1S1Kf!vz$LO3i201zpB0120Q!xD$Q1?Q1GQ1@Q!w|$Q!z1$2S1MO2!sD$HQ10f0Q1LO3!s]1If1Q1K!sL-!sp$>f2Q1?f2Q!x>%Q1MO2f0!sb'S1NQ!yb'4HS1OQ1FQ1?g004eS1Pf1!s]$Q1A!sb%Ng005BS1Q!t9&g005cS1R!t>'KQ13O3S1SO1!tw&2g001iS1TQ1O!sF$Pf2!sa$O!te'!s2$O3pB1000g006ZS1U!s?&Q15Q13!s1$S1VQ11Q12!s7$?f!s<'W!sL&W!sp&!sn+8TS1X!sM&!sH$!tk$2!sk$!s4%?f4!sk&YO2!t$$Y!sI$!sk-9;S1Z!sM&Q1S!u^'Pf5!s9&3!u0-9aS1[!s@+!sS+?f6!s9$f6!sR'Q1P!s:&!sG&7!s3,QQ1>f8f0O2Q1<O2Q!v{,<!v{&\!v{'Q1>f9f!y3$]Q!w$&<Q1PQ1]!sb$!w%$!s3,!tL,U!s;'!v~'<O2S1^!v~/Q1>f:!zc%_!sF&`!sV&`!sv&!st'XQ!sI&!sD$<!w+0<!sq&;f3O2S1a!sq&b!w6&b!w60Q1ZQ!sI&Q1\!w2+Q1>f<f4O2S1c!sC&!w<+Q1[Q!s<+\!{]0=f5O2S1d!sC&d!wC-Q!s<+!sS'>f6!w7+0Q1Qf8!{Z$!wD-A!wD&e!{A+9!w:'AQ1Pf9!|3+?!s2+!w8-!s:&!w7'AO2S1f!{70:!s<&g!sL&g!sk&!w,+!sH&!sC$A!w+0AQ1?f;!sf&h!vz&h!vz3!sH&Q1e!{,,<!s9&!vo/!s;+!sN+?f=!s9$f=!{$/!s:%!sG&>!s3'f5g00:GS1ig00:aS1jg00;GS1k!uo'O2Q1f!ve$1Q14Q15f0!s>&f=Q1iQ1jQ!sS&!{&&^!sS'2Q13f8!uy$f8!sE&fE!sZ1!#3a%V!sZ0@!sZ%@!sE+0!s%5g00;hS1lg00<HS1mg00=4S1ng00=`S1o!sI%BDS1p!s1&mS1q!sb$KO2S1rg00>IS1s!sD%?2S1tQ!s%-g00?QS1u!#8_$vO1S1wO1S1xO1S1yO2S1zO3Q!t6'@0S1{!s1&YS1|!s1%A:S1}!#=J$2S1~Q!t;$Q1vO2S20O3S21!sg%!s?'tQ!t>$2S22!s9'uO2S23O!s$$Q1n!sV1xO2!s71wO2S24Q21O3O3g00AXS25!sI'p!s+$!uy%AO2Q22!u7'Q23!tW4!s%+yO1S26O1S27O1O1O2Q!u`$Q!uF+27O2S28!tr%!tE$CVS29!|`$2Q1lQ1m!u0-!sb%|!s+$}Q1;!sx%!vj+Q20!sP1~!tv%!uz+!uF9<O2!sI$!sB1rQ28!s:5!u+&6O!uv,1z!tC44O3Q20!uK'O3Q!uH%g00DBS2:Q1mO!w+'DbS2;!s7$g00EBS2<!t/$<!xs%E`S2=Q10f4O2f2Q!s2%6O2O4f1!sK%!s:&5O2f3!s2&7O2O4O4g00F\S2>Q10!t'$G:S2?g00G^S2@!s;'HIS2Ag00HhS2BQ2Bg00IHS2Cg00PXS2DQ!sQ&Q2AQ!sG$Q!sB$JLS2E!sB:K0S2F!u5%K[S2G!v3$3O2S2Hg00Q<S2Ig00NJS2J!sA$!#F8%2S2K!u'$LeS2LO7Q!t/9Q!t&$Q2Kg00QcS2MQ!t0&AO2S2NO4Q2LO7O7g00MES2OQ2BO1Q2?!sr9?!u::IhS2P!sY9!td@Ng00L>S2QQ2H!tY'6Q!tT+!sb@!v+%9O2S2RQ2Qg00MgS2S!vh%ORS2T!t1%!sP'C!zB$2KO3!t8'8Q!ufCD!uJVHQ2I!tB'8O2S2U!t>&S2V!saBUQ!wf,<O2S2W!wf+Q!waXQ!w\XWQ!wWVg00P5!w_-B!ze+X!s9-!#N5&O2S2YO3!t7$S!s\$T!tI'!{L+!#N@&!w~%U!w~O!v'n!wT%KO2S2Z!v6WQ2X!u\4ZQ2RO3Q2Y!uJ8!y9CQ!sm-!{4/!s$'g00RJ!sj,CO2S2[g00Rlf0f2Q1ig00S^S2\g00T>S2]O2Q1HQ!s6%^f0f2O2Q2]O3dg00U!wU%3f1O3O4S2^i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!#N-$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:!tn$!s%5!#@n&!z%$_Q15f1!#BA'eg00UiS2`!#C8&HQ10f5!#F3'f8O2f3!#E{-!st'!se$5f!#G6$S2aO2Q1\Q!so1Q1>f6!#Bj$!#K?%f9O2f4!sv/S!sZ2f7!sS'K!tK$9!sS/!tl'!sD$6!s@,!s+>124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:f0f5f<fBfCfJf4f;f3f:f2fAfHO<i2;7__arith!x9$;i2<2H0!s2$<i2=2H5!s2$=i2>3H1!s?%>i2?2r1!s2$?i2@2q!s2%@i2A3H13!s3$Ai2B3H12!s3$Bi2C3H1!sM%C!sk'D2H9!s2$Di2E2r!t'%Ei2F2q!s2%Fi2G2H8!s2$Gi2H2H7!s2$Hi2I2H6!s2$I!tn'J2H4!s2$Ji2K1r!s1$Ki2L1q!s1$Li2M2H!tj%Mi2N2H!ti%Ni2O2H!th%O!s+$<i2P1H!s1$P!#VT%FO2g01GAf1Q1EQ!#@;%Q!#@2+F!#?7$Q!#??%!#93G!#3z$EO2!~:&Q2[Q2^!tE$!t\%!tn%3!#M8&EO2f!v5%;S2bO3O6Q1IQ1Kf1!tk$Hl!s2&!s>&GQ1J!s?$5GQ1GO1O6g01IOg00iU!u=$O2!s'$g01Io!s7$p-!|c$!uT2!#Av%1O2!uT,!#<7PVg00lZ!sB7f3O6!#;<-VO8!u|;!#3a&Q4__p!#3o$Q!u#&11Q14!to%_!|&4Qf0Q2af2f1O!xj%;Q2bO4O6i2R2Hx!so$Ri2S1!s1%So").
Qed.

Lemma lor_rot_asx : forall a s x, Z.lor (Z.lor a s) x = Z.lor (Z.lor x a) s.
Proof.
  intros. apply Z.bits_inj'. intros i Hi. rewrite !Z.lor_spec.
  destruct (Z.testbit a i), (Z.testbit s i), (Z.testbit x i); reflexivity.
Qed.
Lemma lor_rot_dsg : forall d s g, Z.lor (Z.lor d s) g = Z.lor (Z.lor d g) s.
Proof.
  intros. apply Z.bits_inj'. intros i Hi. rewrite !Z.lor_spec.
  destruct (Z.testbit d i), (Z.testbit s i), (Z.testbit g i); reflexivity.
Qed.

Ltac reg_rewrite n lem :=
  let w := getreg n in
  lazymatch w with
  | Z_to_bv 64 ?e =>
      let e' := fresh "e" in let E := fresh "E" in
      remember e as e' eqn:E in |- *;
      rewrite lem in E; subst e'
  end.

Lemma sra63_leb : forall x, 0 <= x < 18446744073709551616 ->
  (if negb (Z.shiftr x 63 =? 0) then 18446744073709551615 else 0) =
  (if 9223372036854775808 <=? x then 18446744073709551615 else 0).
Proof.
  intros x Hx. rewrite Z.shiftr_div_pow2 by lia. change (2^63) with 9223372036854775808.
  destruct (Z.leb_spec0 9223372036854775808 x).
  - rewrite (proj2 (Z.eqb_neq _ _)); [reflexivity|]. Z.div_mod_to_equations. lia.
  - rewrite Z.div_small by lia. reflexivity.
Qed.

Lemma ltb1_eqb0 : forall x, 0 <= x -> (x <? 1) = (x =? 0).
Proof. intros x Hx. destruct (Z.ltb_spec0 x 1); destruct (Z.eqb_spec x 0); try reflexivity; exfalso; lia. Qed.

Lemma sext32_congr : forall x y, x mod 4294967296 = y mod 4294967296 -> sext32 x = sext32 y.
Proof. intros x y H. rewrite <- (sext32_mod32 x), <- (sext32_mod32 y), H. reflexivity. Qed.

Lemma nez_sub_lxor : forall a b, 0 <= a < 18446744073709551616 -> 0 <= b < 18446744073709551616 ->
  (0 <? Z.land (a - b) 18446744073709551615) = (0 <? Z.lxor b a).
Proof.
  intros a b Ha Hb. rewrite land_W64. change (2^64) with 18446744073709551616.
  assert (Hn : 0 <= Z.lxor b a) by (apply Z.lxor_nonneg; split; intros; lia).
  destruct (Z.eq_dec a b) as [->|Hne].
  - rewrite Z.sub_diag, Z.lxor_nilpotent. reflexivity.
  - assert (Z.lxor b a <> 0) by (intros E; apply (proj1 (Z.lxor_eq_0_iff b a)) in E; lia).
    apply eq_true_iff_eq. rewrite !Z.ltb_lt. split; intros _; [lia|]. Z.div_mod_to_equations. lia.
Qed.

Lemma land63_lxor63 : forall x, Z.land (Z.lxor x 63) 63 = Z.land (Z.lxor x 18446744073709551615) 63.
Proof.
  intros x. change 63 with (Z.ones 6). change 18446744073709551615 with (Z.ones 64).
  apply Z.bits_inj'. intros i Hi. rewrite !Z.land_spec, !Z.lxor_spec.
  destruct (Z.lt_ge_cases i 6).
  - rewrite !Z.ones_spec_low by lia. reflexivity.
  - rewrite (Z.ones_spec_high 6) by lia. rewrite !Bool.andb_false_r. reflexivity.
Qed.

Lemma exp0_gcc : forall s, Z_to_bv 64 (s + -15360) =
  Z_to_bv 64 (Z.land (Z.land (s + 18446744073709536255) 18446744073709551615 + 1) 18446744073709551615).
Proof.
  ltac2:(KReplay.run1z (kr_t_SFW1_lemmas ()) [] "##n'p%1p%2p'2g0000S10g00nJg001iS11f0g00A:S12g002dS13Q!s%=g00NmS14Q!s%$g003IS15O1O1S16O1S17O1!s$7S18O2S19g00__S1:Q11Q!s+$!tL$2FS1;Q!s|'!s%:!tV/4!s%~!s%Q!uf:!s$iS1<!sGC=O2S1>Q!v]E!s%/!s|D?O2S1@!s|$5O1O2S1AQ!s;%Bg000NS1CQ!y]$0lS1DQ1Ag00dg!sV$3!sY%1!s3'!s%2!yB&EO1S1F!t='G!t2%HO2!s|%3nS1IQ10Q1DQ11f1Q!yT%JQ1HO2S1KQ1Df0!s3$O3i201zpB0120Q!td$!s[$>Q!st&Q!so&K!s=$!su$0!uN,!sL&!so$!sj%g005BS1LQ19!u8:!s%~!s%dGO1!s$~!s$<S1MO2g005c!w5'Mg006<S1NO3S1OO1S1P!sA'JQ11g004HS1Q!sO%4eS1R!s?$MO2O2!wm$!s3'O3pB1000g006ZS1S!s@'g007AS1TQ1N!s6$S1Ug007]S1Vg0088S1W!sA$!x`$2!yW&X!sQ&YO2Q1TQ1Y!t3&!t1+8TS1ZQ!sN&!sI$MQ1NO2S1[Q1V!s7'!sz$3!sz&\!sz&]O2Q1WQ1]!sW$!sz-9;S1^Q!sN&Q1O!u~'RQ11f4!sl&_!sD&N!uf-9aS1`Q!sA+!s_+!tM$5!s_&a!sD&a!s_'!t#$!s<'!sT'6!sT$!s;,L!s>%!sD&7Q1=!sD+!|%,M!s'+P!tI/!s[&8!s[<S1b!sM$Q!vK$RQ1b!w,&!s`$!s3'!t~,S!s;'Q1U!w+$!x$+!t=-9!t=>c!s-&dO!wz%d!t1&!t/'ZQ!sI&Q!x53!t/-:!t/>e!s-&fO!xR%f!xR0Q1^Q!sI&!xM1!t+-;!t+>g!s=&!xj+Q1`Q!s<+!xe/!sw-<!sw>h!s=&h!y&0!s<'!sq4=!xmC!yG%!sU'>!sU>!y?+!sS'?!sS7S1i!y71i!sG$O!y7%!s3'!y70!s;%!y74!t5'@!t59j!v/&kO!y/%k!t%&!y/-!sI%!y/4!t#'A!t#9l!t#&mO!y#%m!y#5!sI%!~N2!s|&B!s|9n!s8&!xw1n!so3!tm-C!so9o!s8&o!xo0!s<'!si1D!x=>!xg&fE!sJ/!xR,fF!s>$S1p!x=1p!w,&!t0$!s3'!x=0!s;%!x=5fG!sx&q!w#&rO!x$%r!sl&!x$-!sI%!x$5fH!sj&s!sj&tO!wk%t!wk5s!vz3RQ11fI!sg&u!wV8u!wV7fJ!sZ&v!sD&v!wA0v!wA1fK!vo/0f5g00:GS1wg00:ag00;G!#:v&!vD$eS1xO1!vJ+f0!v4$f0!sH&f=Q!sF18!sF%8!sF'E!sF2@!sF%@!sF'M!sF2H!sF%H!tP+0!s%;g00;hS1yg00<HS1zg00=4S1{g00=`S1|!sI%@0S1}!s1&Y!s_$2!zj+~g00>IS2!st&?2S21Q!s%7g00?QS22O1O1S23O1S24O1S25O1S26O1S27O1S28O1S29O2S2:O3S2;Q!tS$Q!tN$Q1~Q!t7$Q28O2S2<O3!sE:5O2S2=!sE+!s<&1Q!tM$2S2>!s9'2O2S2?O3!s$%g00AXS2@Q!up'BD!s-&m!t-$MO2Q2?O3S2A!t$49!t$%B!s?':!sH17O2!s716O2S2C!s:'=!u943O2S2D!th'!tn+CVS2E!xD%yQ1zQ1{!t?4<!s{-!v<2>O3Q!ue,Q!u`'Q!uF+!sQ,B!v\,;!t$3!sL,C!w&34O2Q!u,1Q!t~%g00DBQ1zO1!u@&Db!s4$g00EBS2F!sd$!s+,g00E`S2GQ10f8O2f4g00F>S2HQ10O1O4f2Q!sC%6O2O4f1!sb/!s@&9O2f5Q!sX,3!s>&7O2O4O!sw$\!sB$g00G:S2Ig00G^S2J!s;'HIS2Kg00HhS2LQ2Lg00IHS2MQ2IQ!sL&Q2KQ!sB$Q2Mg00Ih!s?:JLS2N!sB:K0S2O!ui%K[S2PQ!z%&S2Qg00L>S2RQ!s<&NO2S2S!u2$LeS2TO7O6S2Ug00MES2VQ2LO1Q!t79Q!t2'MgS2W!s1%NJS2X!t#$4!~/'2Y!t:'=O2O3Q2RQ!sT'ORS2Z!v}$QQ!s],EO1!sO%!s8%!{=$[O3O4Q!tm$8Q!te+!vS8!s=<UQ!uFG!tk%Q2[!u+'!#;I&!u1-Q!u+3F!u#/!#WA$5O1!uu%\!u1Mg00PXS2]!tl9!u'@Sg00Q<S2^!tT'3!wF+_!tM&!shB_g00QcS2`Q2Q!u#'7!w2~!w2$\!vr=3!yZ+!wC&_!xrO!vbXQ!v],5O2S2a!vXIaQ!vS~!vS6!vM%!|e+8!zZAE!sE%a!v\8!uNCRQ!yU+O8!s$,g00RJ!sa,!#T,$Rlf0f2Q1wg00S^S2bg00T>S2cO2Q1IQ!s6%^f0f2O2Q2cO3dg00UJ!ts$Nf1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!#Zd$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;i2<4__x9!s4$<!u/$!s%;Og00Ui!#Cx$S2d!#GI+3!#Cp%!#GF%f9O2S2ef7!#G7,!sU/8!#HR-1Q2ef6O2S2f!#D|+!#C&&3!#C&$3!#C&&!sl'f8!s_&5!#HB-!s\'4!s\%4!s\3!tJ&8O2Q!t;/!sw$6f7!s8'!s+D124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0f6f=f5fDf<fKfQfCfJf;fBf2fIf1fPO?i2=7__arith!xw$=i2>2H0!s2$>i2?2H5!s2$?i2@3H1!s?%@i2A3H1!s@%Ai2B2r2!s2$Bi2C2q!s2%Ci2D3H18!s3$Di2E3H17!s3$Ei2F3H16!s3$F!sk'G3H14!s3$Gi2H2r1!s2$Hi2I2q!s2%Ii2J3H13!s3$Ji2K3H1!t:%Ki2L3H1!sM%L!tr'M2H9!s2$Mi2N2r!u2%Ni2O2q!s2%Oi2P2H!tp%Pi2Q2H!to%Qi2R2H!tn%R!s+$?i2S2H!tm%Si2T1r!s1$Ti2U1q!s1$Ui2V2H!tj%Vi2W2H!ti%Wi2X2H!th%X!s+$>i2Y1H!s1$YQ1@g015GS2gQ1>O1O6Q1BQ2gQ1AO1O6O3i2Z1s!|3$Zo").
Qed.


Definition to_d_pack (dE dS a_hi : Z) : Z := Z.lor (Z.lor (shl64 dE 52) (shl64 (shr64 a_hi 63) 63)) dS.

Definition to_d_normD (sig1 exp0 : Z) : Z * Z :=
  let carry := shr64 sig1 52 in (add64 carry exp0, Z.land (sub64 carry 1) sig1).

Definition to_d_normal (a_lo sigHi candM1 : Z) : Z * Z :=
  let sig0 := Z.lor (shr64 a_lo 60) (shl64 sigHi 4) in
  let roundBits := shr64 (shl64 a_lo 4) 4 in
  let exp0 := add64 candM1 1 in
  let sig1 := trunc_round sig0 roundBits in
  to_d_normD sig1 exp0.

Definition to_d_subD (sig1 : Z) : Z * Z :=
  let carry := nez64 (shr64 sig1 52) in (carry, Z.lxor sig1 (shl64 carry 52)).

Definition to_d_subC (srLo sigHi1 shift mM64 sticky : Z) : Z * Z :=
  let srHi0 := shr64 sigHi1 (Z.land shift 63) in
  let srHi := Z.land (sra63 mM64) srHi0 in
  let sig0 := Z.lor (shr64 srLo 60) (shl64 srHi 4) in
  let roundBits := Z.lor (shr64 (shl64 srLo 4) 4) sticky in
  let sig1 := trunc_round sig0 roundBits in
  to_d_subD sig1.

Definition to_d_subB (a_lo sigHi1 shift shNZ slLo slHi : Z) : Z * Z :=
  let stickySrc := Z.lor slLo slHi in
  let m := zext32 shift in
  let sticky0 := nez64 stickySrc in
  let mM64 := sub64 m 64 in
  let sticky := Z.land shNZ sticky0 in
  let srLo := if negb (is_neg64 mM64) then shr64 sigHi1 (Z.land m 63)
              else Z.lor (shr64 a_lo (Z.land shift 63)) (shl64 (shl64 sigHi1 1) (Z.land (not64 m) 63)) in
  to_d_subC srLo sigHi1 shift mM64 sticky.

Definition to_d_subA (a_lo sigHi srcExp k shift : Z) : Z * Z :=
  let expNZ := nez64 srcExp in
  let shNZ0 := Z.lxor k srcExp in
  let negsh := sext32 (sub64 0 shift) in
  let implicit := shl64 expNZ 48 in
  let shNZ := nez64 shNZ0 in
  let nW := sext32 (sub64 128 shift) in
  let t0 := shl64 a_lo (Z.land negsh 63) in
  let sigHi1 := Z.lor sigHi implicit in
  let n := zext32 nW in
  let nM64 := sub64 n 64 in
  let slLo := Z.land (sra63 nM64) t0 in
  let slHi := if negb (is_neg64 nM64) then shl64 a_lo (Z.land n 63)
              else Z.lor (shl64 sigHi1 (Z.land negsh 63)) (shr64 (shr64 a_lo 1) (Z.land (not64 n) 63)) in
  to_d_subB a_lo sigHi1 shift shNZ slLo slHi.

Definition to_d_range (a_lo sigHi srcExp : Z) : Z * Z :=
  if negb (srcExp <=? 0x43fe) then (2047, 0)
  else
    let expZ := eqz64 srcExp in
    let k := Z.lxor expZ 0x3c01 in
    let shift := sub64 k srcExp in
    if lt_s64 112 shift then (0, 0)
    else to_d_subA a_lo sigHi srcExp k shift.

Definition to_d_core (a_lo a_hi : Z) : Z * Z :=
  let srcExp := shr64 (shl64 a_hi 1) 49 in
  let sigHi := shr64 (shl64 a_hi 16) 16 in
  let candM1 := add64 srcExp 0xffffffffffffc3ff in
  if negb (2045 <? candM1) then to_d_normal a_lo sigHi candM1
  else
    let isNaN := if Z.lor a_lo sigHi =? 0 then false else negb (negb (srcExp =? 0x7fff)) in
    if isNaN then (2047, Z.lor (Z.lor (shr64 a_lo 60) DQUIET) (shl64 sigHi 4))
    else to_d_range a_lo sigHi srcExp.

Lemma lo64_words : forall lo hi, (0 <= lo < 2^64)%Z -> lo64 (lo + 2^64 * hi) = lo.
Proof.
  intros lo hi H. unfold lo64. rewrite wrap64_mod.
  rewrite Z.mul_comm, Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Lemma hi64_words : forall lo hi, (0 <= lo < 2^64)%Z -> (0 <= hi < 2^64)%Z -> hi64 (lo + 2^64 * hi) = hi.
Proof.
  intros lo hi Hl Hh. unfold hi64. rewrite wrap64_mod, Z.shiftr_div_pow2 by lia.
  rewrite Z.mul_comm, Z.div_add, Z.div_small by lia. apply Z.mod_small. lia.
Qed.

Lemma f128_to_d_split : forall a_lo a_hi, (0 <= a_lo < 2^64)%Z -> (0 <= a_hi < 2^64)%Z ->
  f128_to_d (a_lo + 2^64 * a_hi) = (let '(dE, dS) := to_d_core a_lo a_hi in to_d_pack dE dS a_hi).
Proof. intros. unfold f128_to_d. rewrite lo64_words, hi64_words by lia. reflexivity. Qed.


Definition to_d_pack_g (dE dS sgn : Z) : Z := Z.lor (shl64 dE 52) (Z.lor dS sgn).

Lemma f128_to_d_split_g : forall a_lo a_hi, (0 <= a_lo < 2^64)%Z -> (0 <= a_hi < 2^64)%Z ->
  f128_to_d (a_lo + 2^64 * a_hi) =
  (let '(dE, dS) := to_d_core a_lo a_hi in to_d_pack_g dE dS (Z.land a_hi 9223372036854775808)).
Proof.
  intros a_lo a_hi Hl Hh. rewrite f128_to_d_split by assumption.
  destruct (to_d_core a_lo a_hi) as [dE dS]. unfold to_d_pack, to_d_pack_g.
  unfold shl64 at 2. rewrite wrap64_mod. change (2^64) with 18446744073709551616.
  rewrite <- land_W64, signbit63 by (change (2^64) with 18446744073709551616 in Hh; lia).
  rewrite (Z.land_comm 9223372036854775808 a_hi).
  apply Z.bits_inj'. intros i Hi. rewrite !Z.lor_spec.
  destruct (Z.testbit (shl64 dE 52) i), (Z.testbit dS i), (Z.testbit (Z.land a_hi 9223372036854775808) i); reflexivity.
Qed.

Lemma round_even_g : forall x, 0 <= x ->
  Z_to_bv 64 (Z.land (Z.land (x + 1) 18446744073709551615) 18446744073709551614) =
  Z_to_bv 64 (Z.land (Z.land x 1 + x) 18446744073709551615).
Proof.
  ltac2:(KReplay.run1z (kr_t_SFW1_lemmas ()) [] "#$Wcp%1p%2p%3p%4p'2g0000S10g0088S11g006<S12f0O2S13g00nJg00__S14Q14g001iS15f1g002FS16g003IS17O1O2S18Q!s8$NmS19Q!s%~!s%~!s%$7O1O1S1:O1S1;O1!s$~!s$<S1<!s,%=O2S1>!vw%2dS1?Q!s@%O2S1@Q14Q15Q14f1Q16Q!wN'Af!s,$BQ!sd%Cg000NS1DQ!xX$1LS1E!s`$>!sG&F!s4'!si'O2!sQ%3nS1G!s1%0lS1Hf0g00dg!sO$?!vF+I!s6'!s%2!sE&JO1S1K!uM'L!tq%MO2S1NQ1H!u9,2!tN,f2O2S1O!tm$Q!sR%PO3i201zpB0120Q!uC$!se$>!sG$!s4$G!s:'Ef0!s~$4Q15!s~/S1Q!sz&!u`/!se$PO3!t%48!tJ&R!t+2Q1NQ14f0!smJB!tp7!s+$HQ1Q!t2&S!s-&T!u+$S!t%6N!t%6RQ1I!t%6Tf0!s]+!t5%O!s4&MO2!sm4f1!sl:!s/$S!sC$!su25f0f!s:,!s{7!v\$IO2S1U!up=!yM8!s%~!s%dLO1!s$~!s$8S1VO1S1WO1S1XO2Q1XO2S1Y!xP%X!wY-Q1Hf2!w:$!wa%!sS'!wa'g005BS1Z!wI-8!st&[!sT&U!sY&g005cS1\!w}'XQ12O3S1]O1S1^!s<'EQ1Y!x8'!y9$S1_Q15g004HS1`Q1Xg004eS1aQ1_!tY%!t|%!s3'O3pB1000g006ZS1b!s@'g007AS1cQ1!ue'dg007]S1eQ11!s<$!y_/5f3!~A/f!uq,!sE$f!tl+g!st&hO2Q1cQ1h!tV&!tT+8TS1iQ!sN&!sI$!up$2S1jQ1e!s7'!tJ14!tJ/k!tJ2k!tJ+l!tJ&mO2!u:$m!t#$!tJ-9;S1nQ!sN&Q1]!w+'a!t<05!t</o!t<2o!t<+p!s;&!w%/9aS1qQ!sA+]!}J75f6!t//r!t/2r!t/+s!s;&s!t/'!tw$!s<'!s|47!s|/t!s|2t!#3h'!sc'Z!s]%Q1Hf!#3L$f8O!{8-Q!zB,!sM'9!sM%9!sH&S1u!s?$`!ww$aQ1u!s=$!t?&!s3'!u2,b!s;'Q1dQ!y|0!t/':!t/%:!t/+v!s-&wO!y@%w!s{&!sy'iQ!sI&Q!yS3!sy';!sy%;!sy+x!s-&yO!y:%y!y:0Q1nQ!sI&!y51!sv'<!sv%<!sv+z!sS&!u_-qQ!s<+!xo/!si'=!si%=!si+{!sS&{!xV0!s<'!sc1>!sc%>O!wq0!x=%!sG$?!sG%?O!x54!sE$@!sE%@O2S1|!x,1|!v{&!t;$!s3'!x,0!s;%!x,4!t#$A!t#%AO2S1}!uO&~O!w}%~!ss&!w}-!sI%!w}4!sq$B!sq%BO2S20!sq%21O!wu$21!wu4!sI&!wu1!sn$C!sn%CO2S22!wm7!s<+]!{Q3D!sa%DO2S23!sK%23!we/!s<'!s[/E!s[%E!w]0fF!s<$Q!#87+I!#87$24O1S25!s<%fG!wR'IQ1afG!}d+H!s2+!wP-!s:&Q!#7d%IO2S26!wZ/fH!s<&7!sL%27!sk&!wH+!sH&!si$!t_$2S28!wR'IQ1HfI!si&9!w@&9!w@3!sH&Q24!w?+fJ!s|&!w,/!s;'!sN,HfK!vI%K!vq-!s:&!sG&L!s3,!#4W%fM!#56+!{b/!#4U/fN!sK2S2:!{L02:!{L-!s3+!{L/!s;&!#4S7fO!t,4;!s-&<!w0&<!sy&!{R,!sI&!#4Q7fP!sw4=!s-&>!w>&>!{X5=!zu3!#4O%fQ!st4?!sQ&!{^1?!sg3!t]'R!sg4@!sQ%2@!{d0!s<&!sa/S!we9!#4I%fT!sE4!#4G+fU!#:Y,2A!ww1A!vo&!ww$!s3'!ww0!s;%!#4E4fV!s}/B!uG&CO!wo%C!sq&!wo-!sI%!#4C4fW!so/D!so&E!wg&E!wg5D!v~3aQ15fX!sl/F!w_8F!w_65fY!s_/G!wW&G!wW0G!wW05fZ!w54!wO'[!s@/!}N$5!wO,\!t8/H!#4B-Q2H!#4C+!s3,!wO0!#3Z%!#4:0Q15f]!s}/!#3_&J!wO&J!#4J2Q!sI&Q!#4@0Q15f^!so/!#37$S2L!wO&L!wO5K!#4Q3Q15f_!sl/M!#4a5Q!s<'!#4b,Q15f`!s_/N!sI&N!wO0N!#4t,Q15fa!w5310f5g00:GS2Og00:aS2Pg00;GS2Q!#7u&!vc$eS2RO1!ux$3Q1cf0!sA&f=Q2OQ2PQ!sV&!|+&deS2S!sV&1Q1!#CU%cf!#KF$O2fEQ!sF1@!sF%@!sF'MQ!t>+!sF$H!sF%!xX'fU!sf2P!sF%P!sf']!sF2!z4$cfX!sF'e!sF2`!sF%`!u8+0!s%Mg00;hS2Tg00<HS2Ug00=4S2Vg00=`S2W!sI%>IS2X!s1%?2S2YQ!s%^g00?QS2ZO1O1S2[O1S2\O1S2]O1S2^O1S2_O1S2`!#P_%2aO1S2bO1S2cO1S2dO1S2eO1S2fO1S2gO1S2hO1S2iO1S2jO1S2kO1S2lO2S2mQ!u8'@0S2n!s1&YS2o!s1%A:S2p!zF+qQ!u[$Q2jO2S2rO3S2s!sg+BDS2t!s1&mS2u!v]$!|D$v!s]'gO2S2wO3!sZ%!s<'cO2S2xQ!tL$Q!t2,aO2S2yO3O3S2zO3O3O3Q2V!sD'ZO2S2{!s7$!sr%r!s/'!sm2iO2S2|O3S2}!tE1dO2S2~Q2xO3S30!t,+!sI%t!s+$vQ2{O3S31!s=4!si%YQ!wl$2S32!uK3YQ2lO1S33O2S34!sB's!ts4wO3S35!sb1_O2!u=4]O2S36!u}%!s$'!t~$!uz/!sZ%o!s+$pQ1!#`C&O2S37Q2m!tr3fO2S38Q!us%S39!sp-!u;+!s%'33O1S3:O1S3;O1S3<O1S3=O2S3>!sZ03<O2S3?!s:1;O2S3@!uJ,34!t@%A!w<132!s]'{!tP'^O2!u`=37Q3?!uK,!xp+w!u<1eO2S3BQ2~!vV0!x?/!zj%!#]U$W!vP'C!xk$!sO03CQ3>!s:,!w52W!s^%D!tF'kO2S3E!si2!t:&XO2S3FQ2rO3!uC'!s^+hO2S3G!xU2!t@/q!wf7=O1S3HO1S3IO1S3JO1S3KO2O3S3L!ud:!#j:&O2!wo'HO2S3M!u%+3@!tG4mO3S3N!s='}!sF338!uf,x!tu'bO2S3O!zx/O3g00AXS3P!v~1FQ3!u$$Q!tO'1!sF3!sy&\O2S3R!we3!sE+`!uo%S!xw1!vG%KO1S3T!ul%!sD-3TO2S3U!uG037!sC'IO!~@33:O2S3V!{2&!uQ2CVS3WO2!s$;Q2TQ2U!{_-E!t%'!{&'!~q+38!wC-~O3S3X!y-0!{{-!w],|!sc-!s/%6Q3RO!yf5{!w6&Y!sr,!~e/!#5O434!y3,!tq+XQ!#7G&!}`6!vK%JO2S3Z!v{02qQ!z%-!t0,@!t0,EQ2}!ud<!st2!}=+!{<-!}c5qQ3V!t-0!s/%G!s/'B!sU4OO3Q!#9}$!s$,!vF$Y!t`4!yS'3M!tH$!w0/!sB,!}C'3?!ua$!sM$!{m+!{_E[!zG-!{F,!sK+y!vo6U!u{6?O3Q!#6}$!uL-!zq?!s$%g00DBQ2UO1O!{O%Db!s4$g00EBS3[!tU$!s+,g00E`S3\Q10f8O2f4Q!s2%<O2O4f2!sQ'!s:$:O2f6!s2&>O2O4O4f1!ss/!sB&9O2f5!s2&=!sn$3!sF0;O2f7!s2&?!sn%O4g00F\Q10!tx$G:S3]g00G^S3^!s;'HIS3_g00HhS3`Q3`g00IHS3ag00PXS3bQ!sQ&Q3_Q!sG$Q!sB$JLS3c!sB:K0S3d!u|%K[S3eQ10!#XM$3fg00Q<S3gg00NJS3h!sA$9!#=H+S3iO2S3j!u0$LeS3kO7Q!t79Q!t2$Q3jg00QcS3lQ!t8&IO2S3mO4Q3kO7O7g00MES3nQ3`O1Q3]!sr9]!uB:IhS3o!sY9!td@mg00L>S3pQ3f!tY'6S3qQ!tW+!se>g00MgS3r!sp$!vB+!#Eb$3s!u^'!#Lb&O3S3tQ3pQ!sW$g00ORS3u!tT%!se';!|L$3jO3!t['8Q!v1Cb!umVfQ3g!tB'!#sq$!$#n'3v!u6%w!tP&!spBwQ!x@,XO2S3x!x@+Q!x;XQ!x6XxQ!x13y!x1HQ!wY-Q!wT&x!v8-:!x$%Q3w!wY~!wY4JO2S3z!wGIz!wG$!w<e!vNKw!vN=9Q!yS%O3Q3z!vN~!vN49Q1J!zt%{!vSI{!vS$m!vSd!#3-HQ3s!vS4m!vS-i!vS'{!vS~!vS4:O2S3|!vNI|!y{~!y{7r!wl'sO3!}V?!vY,|!#61~!#615!#84%}!v^I}!v^~!v^7|!vS=K!vN%}!vN~!vN47O2S3~!vII~!vI~!vI5g00P5!tF$zQ3j!z'>3v!vV%~!vV8!uHCpQ!y@+O8!s$=g00RJ!sq,aO2g00Rlf0f2Q2Og00S^S40g00T>S41O2Q1GQ!s6%^!$58%41O3dg00UJ!w?$2f1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!$1[$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;i2<4__x9!s4$<i2=5__x10!s5$=i2>!s5$!t\%>i2?!s5$!t]%?i2@!s5$!t^%@i2A!s5$!t_%Ai2B!s5$!t`%B!v1$!s%M!#et&4!#et$4!#h^'4g00UiS4!#j}%S43!#j9&k!#m>'f@O2f6!#m+-!su'=!su%=!#fk']Q!sp,!#k''r!#rY'fA!$$S$!sp5!#zq$f7!sp'!sd'f!#s>+fB!$,}$!sc5>O2S45Q1c!$&#%O2Q!u>'f!#xw'I!sf$@!sf1!s\+!tD1Q15fB!$+=$!tK'CO2S46!sf3!tN%;!u3%;!u34BQ15Q46f=!s\7!#yR$f<!tK5EfAfB!tK%46f>!sc/!s}$>f?!s8'!s+t124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$Bf0f9f@fGf?fNfUfMf\fTfcf8fFfjf[fbf7f>f6fEf5fLf4fSf3fZf2faf1fhOMi2C7__arith!~5$Ci2D2H0!s2$Di2E2H5!s2$Ei2F3H1!s?%Fi2G3H1!s@%Gi2H3H2!s@%Hi2I3H2!s@%Ii2J3H3!s@%Ji2K2r!s?%Ki2L2q!s2%Li2M3H33!s3$Mi2N3H32!s3$Ni2O3H31!s3$O!sk'P3H29!s3$Pi2Q2r4!s2$Qi2R2q!s2%Ri2S3H28!s3$Si2T3H27!s3$Ti2U3H26!s3$U!tr'V3H2!s`%Vi2W2r!tY%Wi2X2q!s2%Xi2Y3H2!s3%Yi2Z3H2!tr%Zi2[3H2!tr%[!s+$Hi2\3H1!tr%\i2]2r!sR%]i2^2q!s2%^i2_3H1!tr%_i2`3H1!tr%`i2a3H1!tr%a!s+$Gi2b3H1!tr%bi2c2r!t?%ci2d2q!s2%di2e3H1!tr%ei2f3H1!t:%fi2g3H1!sM%g!s+$Fi2h2H!tq%hi2i2r!wk%ii2j2q!s2%ji2k2H!tp%ki2l2H!to%li2m2H!tn%m!s+$Ei2n2H!tm%ni2o1r!s1$oi2p1q!s1$pi2q2H!tj%qi2r2H!ti%ri2s2H!th%s!s+$Di2t1H!s1$tQ1HQ1[Q1IO2g01KQ!$Cb$Q1Ig01L7!#7#&!~7%XQ1`!#x@&!$I,'6Q1VO1S47Q2O!sL$`Q4!$1P&O4O4O6Q1Ag017QS48f1O1O6Q14Q1!$'\-48Q1R!s@%Cg015GS49Q1B!s8%>Q49Q18!s3%F!s3$>!s3%@g01LQ!s5&O3i2u2Hx!tf$ui2v1!s1%vo").
Qed.

Lemma to_d_shift_facts : forall srcExp, 0 <= srcExp <= 15360 ->
  Z.lxor (Z.land (Z.lxor (Z.b2z (srcExp =? 0)) 15361 - srcExp) 18446744073709551615) 9223372036854775808
    <= 9223372036854775920 ->
  Z.b2z (srcExp =? 0) = 0 /\ Z.land (Z.lxor (Z.b2z (srcExp =? 0)) 15361 - srcExp) 18446744073709551615 = 15361 - srcExp
  /\ 1 <= 15361 - srcExp <= 112.
Proof.
  intros srcExp Hs. destruct (Z.eqb_spec srcExp 0) as [E|E].
  - subst srcExp. intros K. exfalso. apply K. vm_compute. reflexivity.
  - cbn [Z.b2z]. change (Z.lxor 0 15361) with 15361.
    rewrite land_W64_small by lia. change 9223372036854775808 with (2^63). rewrite zb_lxor_pow2 by lia.
    rewrite (Z.div_small (15361 - srcExp)) by lia. change (2^63) with 9223372036854775808. change (0 mod 2) with 0. lia.
Qed.

Lemma lxor1_b2z : forall b, Z.lxor (Z.b2z b) 1 = Z.b2z (negb b).
Proof. intros [|]; reflexivity. Qed.

Lemma landM32_swrap_land64 : forall x,
  Z.land (Z.land (bv_swrap 32 x) 18446744073709551615) 4294967295 = Z.land (Z.land x 18446744073709551615) 4294967295.
Proof.
  intros x. rewrite land_swrap32_sext32. change 4294967295 with (2^32 - 1). rewrite !zb_land_mask, land_W64 by lia.
  change (2^32) with 4294967296. rewrite sext32_low. change (2^64) with 18446744073709551616.
  rewrite Z.mod_mod_divide by (exists 4294967296; reflexivity). reflexivity.
Qed.


Lemma shl13_shr16 : forall x, 0 <= x < 18446744073709551616 ->
  Z.shiftr (Z.land (Z.shiftl x 13) 18446744073709551615) 16 = Z.land (Z.shiftr x 3) 281474976710655.
Proof.
  intros x Hx. rewrite land_W64, Z.shiftl_mul_pow2, !Z.shiftr_div_pow2 by lia.
  change 281474976710655 with (2^48 - 1). rewrite zb_land_mask by lia.
  change (2^64) with (2251799813685248 * 8192). change (2^13) with 8192. change (2^16) with (8192 * 8).
  change (2^3) with 8. change (2^48) with 281474976710656.
  rewrite Z.mul_mod_distr_r by lia.
  rewrite <- Z.div_div, Z.div_mul by lia.
  Z.div_mod_to_equations. lia.
Qed.

Lemma lor_rot_bsa : forall b s a, Z.lor (Z.lor b s) a = Z.lor (Z.lor a s) b.
Proof.
  intros. apply Z.bits_inj'. intros i Hi. rewrite !Z.lor_spec.
  destruct (Z.testbit b i), (Z.testbit s i), (Z.testbit a i); reflexivity.
Qed.

Lemma b2z_ltb1 : forall b, (Z.b2z b <? 1) = negb b.
Proof. intros [|]; reflexivity. Qed.

Lemma signbit63' : forall x, 0 <= x < 18446744073709551616 ->
  Z.land (Z.shiftl (Z.shiftr x 63) 63) 18446744073709551615 = Z.land x 9223372036854775808.
Proof. intros. rewrite signbit63 by assumption. apply Z.land_comm. Qed.
