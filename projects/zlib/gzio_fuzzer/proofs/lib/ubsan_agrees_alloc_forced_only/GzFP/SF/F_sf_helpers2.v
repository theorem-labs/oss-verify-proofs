(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/U/F_sf_helpers2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 177 lines of code is new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModelF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.SF Require Import F_sf_helpers.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_sf_helpers2 () := KReplay.lz_vm "##lTI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!ul82eq00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4GzFP4Spec9SoftFloat=clz128_mirror!u~<4land!vD=ad!sC>sub!uvG1!w-@3C!v<78eq_ind_rI45stdpp9bitvector;definitions2bv00!t,>N02C!sg@7Z_to_bv!wi29Datatypes4prod!wo~at=shl!wo-!t7}5sub64K!u`A!|\=6shiftl!vH=bool!wT/!sF81C!sF<negb!z'=l!{'>!ti%!{K?xorK!#4&;1C3!y:%7tactics<f_equal_helpK!}t;!vI>modulo!sF<7div_mod!{a83no!#4e=mul!sC=div!sC<=mod_pos_bou!~P>!sM$neg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL4!tA3>pow!th$nonneg!#6+74True!#8s=:pow!sf&!z?=list02I4!sj&9micr!u$$:ZM!s1';!t#%!}0$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK2!v2<3nat!sEC1!u|N2!taK5!sOK7!tLN1!xjB1I!sFA!x^76VarMap1t!xP8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x~8!t|37!sJF4K!uHL1!{q>5PExpr!{sF3Op2!y9?!us$!sF=6option!xW8!tZ2!sIF3!sIE5!uHI5!w1F!sqJ3!yO<8B!sq&!sH6!}D-CZ!sT$Checker_sound!sXA=!sX0!sR6!|4&4f!zw5!#8i$5False!#C%p2SF=F_sf_helpers2;landM32_mod!t7~s2:land63!t6s3Lib7SFModel8land_W64!t/tZBridge>!#G{%_!uB$4!#=K;!tW%0_!#@`=eqb!#A[75proj2!#B_<eqb_eq!sa86eq_sym!us{<zb!un$_mask!u2=!#Dk<3le!#G,<6leb_le!uO<i!|~89SatDivModCZ_mod!#A`%!s,&!sWCdiv!sW1!#96;:comparison!#J#=!sL/2K!#Ct<1!wis9LiaTuning9zify_done!#6;E!#7QE!{J=?!#Ka$!vc$pow2!#OF}8is_neg!~6q!t226zext3!u<~t5shl!u9~at5not!t/~at5sra63!#8t~25nd_hi!t1~!t1%lo!t1~s26nd_clz!#Z@@8bv_swrap!#VWA2!#7w~lxor_ones!~iE7!vQ~s2=!v%$32_arith!#<H=or_comm!t[~s2<shr_!#?3~idge9zr_!#Z}%!t0z6zr_lit!t,{;z!vC&li!#Zv=lt!#>3>tb_lt!x:~!#F_%!{I$!#Bm=7eqb_neq".
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.SF Require Import SF_buildtac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac flia ::= flia_fast.
Local Ltac blia ::= blia_fast.
Local Ltac step ::= step_fast.
Local Ltac zsimp ::= zsimp_fast.


Lemma shr56_mul64_range : forall y k, 0 <= Z.shiftr (mul64 y k) 56 < 256.
Proof.
  intros. unfold mul64. pose proof (wrap64_range (y * k)) as H.
  rewrite Z.shiftr_div_pow2 by lia. split. { apply Z.div_pos; lia. } apply Z.div_lt_upper_bound; lia.
Qed.

Lemma clz64_mirror_range : forall x, 0 <= clz64_mirror x < 256.
Proof. intros x. unfold clz64_mirror. cbv zeta. apply shr56_mul64_range. Qed.

Lemma clz64_mirror_land : forall x, Z.land (clz64_mirror x) 18446744073709551615 = clz64_mirror x.
Proof. intros. rewrite land_W64. apply Z.mod_small. pose proof (clz64_mirror_range x). lia. Qed.

Lemma b2z_shl6 : forall b, Z.land (Z.shiftl (Z.b2z b) 6) 18446744073709551615 = Z.shiftl (Z.b2z b) 6.
Proof. intros [|]; reflexivity. Qed.

Lemma clz128_val_range : forall w b, 0 <= Z.lor (clz64_mirror w) (Z.shiftl (Z.b2z b) 6) < 2^64.
Proof.
  intros. pose proof (clz64_mirror_range w).
  apply Z_lor_range; [lia | destruct b; cbv; split; congruence].
Qed.

Lemma lor_lt_256 : forall a b, 0 <= a < 256 -> 0 <= b < 256 -> 0 <= Z.lor a b < 256.
Proof.
  intros a b Ha Hb. split. { apply Z.lor_nonneg; lia. }
  destruct (Z.eq_dec a 0) as [->|Na]. { rewrite Z.lor_0_l. lia. }
  destruct (Z.eq_dec b 0) as [->|Nb]. { rewrite Z.lor_0_r. lia. }
  assert (Hl : Z.lor a b <> 0). { intro E. apply Z.lor_eq_0_iff in E. lia. }
  pose proof (Z.lor_nonneg a b).
  change 256 with (2^8). apply Z.log2_lt_pow2; [lia|].
  rewrite Z.log2_lor by lia. apply Z.max_lub_lt; apply Z.log2_lt_pow2; lia.
Qed.

Lemma clz128_mirror_range : forall hi lo, 0 <= clz128_mirror hi lo < 256.
Proof.
  intros. unfold clz128_mirror. cbv zeta. apply lor_lt_256.
  - apply clz64_mirror_range.
  - destruct (hi =? 0); cbv; split; congruence.
Qed.






Lemma land63_mod : forall y, Z.land y 63 = y mod 64.
Proof. intros. symmetry. apply mod64_land63. Qed.
Lemma landM32_mod : forall y, Z.land y 4294967295 = y mod 2^32.
Proof. intros. change 4294967295 with (2^32 - 1). apply zb_land_mask. lia. Qed.
Lemma swrap32_arith : forall z, bv_swrap 32 z = (z + 2147483648) mod 4294967296 - 2147483648.
Proof. intros. reflexivity. Qed.
Lemma shr_land_W64 : forall x k, (0 <= x < 2^64) -> 0 <= k -> Z.land (Z.shiftr x k) 18446744073709551615 = Z.shiftr x k.
Proof. intros. rewrite land_W64. apply Z.mod_small. apply (zr_shiftr x k); assumption. Qed.
Lemma land_ones_l : forall x, 0 <= x < 2^64 -> Z.land 18446744073709551615 x = x.
Proof. intros. rewrite Z.land_comm, land_W64. apply Z.mod_small. lia. Qed.

Ltac amt := rewrite ?land_W64, ?land63_mod, ?landM32_mod, ?swrap32_arith;
            repeat (rewrite zb_lxor_ones by (Z.div_mod_to_equations; lia));
            rewrite ?Z.shiftr_div_pow2 by lia;
            zb_fold_lits; Z.div_mod_to_equations; lia.
Ltac not_bitop t :=
  lazymatch t with
  | Z.lor _ _ => fail | Z.shiftl _ _ => fail | Z.b2z _ => fail | Z.ltb _ _ => fail | Z.eqb _ _ => fail
  | _ => idtac
  end.
Ltac zeq2 :=
  first
  [ reflexivity
  | lazymatch goal with
    | |- Z.land _ 63 = Z.land _ 63 => first [ amt | f_equal; zeq2 ]
    | |- Z.lor ?a ?b = Z.lor _ _ =>
        first [ f_equal; zeq2 | rewrite (Z.lor_comm a b); f_equal; zeq2
              | lazymatch a with Z.lor ?a1 ?a2 =>
                  first [ rewrite <- (Z.lor_assoc a1 a2 b);
                          first [ f_equal; zeq2 | rewrite (Z.lor_comm a1 (Z.lor a2 b)); f_equal; zeq2 ]
                        | rewrite (Z.lor_comm (Z.lor a1 a2) b), (Z.lor_assoc b a1 a2); f_equal; zeq2 ] end ]
    | |- Z.land ?a ?b = Z.land _ _ => first [ f_equal; zeq2 | rewrite (Z.land_comm a b); f_equal; zeq2 ]
    | |- Z.lxor ?a ?b = Z.lxor _ _ => first [ f_equal; zeq2 | rewrite (Z.lxor_comm a b); f_equal; zeq2 ]
    | |- Z.add ?a ?b = Z.add _ _ => first [ f_equal; zeq2 | rewrite (Z.add_comm a b); f_equal; zeq2 ]
    | |- Z.shiftr _ _ = Z.shiftr _ _ => f_equal; zeq2
    | |- Z.shiftl _ _ = Z.shiftl _ _ => f_equal; zeq2
    | |- Z.b2z _ = Z.b2z _ => f_equal; zeq2
    | |- Z.ltb _ _ = Z.ltb _ _ => f_equal; zeq2
    | |- Z.eqb _ _ = Z.eqb _ _ => f_equal; zeq2
    end
  | lazymatch goal with |- ?l = ?r => not_bitop l; not_bitop r end; amt ].
Ltac strip_lands :=
  repeat match goal with
  | |- context [Z.land (Z.shiftr ?x ?k) 18446744073709551615] =>
      rewrite (shr_land_W64 x k) by (first [zrange | zrange_nonneg | lia])
  end.

Ltac fix_lit_store :=
  try (lazymatch goal with
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) =>
           change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z)); mem_after_store
       end).

Definition nd_hi (sigHi sigLo : Z) : Z := let '(h, _, _) := norm_denormal sigHi sigLo in h.
Definition nd_lo (sigHi sigLo : Z) : Z := let '(_, l, _) := norm_denormal sigHi sigLo in l.
Definition nd_clz (sigHi sigLo : Z) : Z := let '(_, _, c) := norm_denormal sigHi sigLo in c.
Lemma norm_denormal_eta : forall sigHi sigLo,
  norm_denormal sigHi sigLo = (nd_hi sigHi sigLo, nd_lo sigHi sigLo, nd_clz sigHi sigLo).
Proof. intros. unfold nd_hi, nd_lo, nd_clz. destruct (norm_denormal sigHi sigLo) as [[h l] c]. reflexivity. Qed.

Lemma nd_clz_eq : forall sigHi sigLo, nd_clz sigHi sigLo = clz128_mirror sigHi sigLo.
Proof.
  intros. unfold nd_clz, norm_denormal.
  destruct (shl128_mirror sigHi sigLo (sub64 (clz128_mirror sigHi sigLo) 15)) as [h l]. reflexivity.
Qed.
Lemma nd_clz_range : forall sigHi sigLo, 0 <= nd_clz sigHi sigLo < 256.
Proof. intros. rewrite nd_clz_eq. apply clz128_mirror_range. Qed.

Ltac nd_model :=
  unfold nd_hi, nd_lo, nd_clz; cbv beta zeta iota delta [norm_denormal shl128_mirror clz128_mirror];
  change b2z with Z.b2z; unfold_sf; zb_fold_lits;
  decide_tests_b;
  change (Z.b2z false) with 0; change (Z.b2z true) with 1; zb_fold_lits; rewrite ?Z.lor_0_r;
  decide_tests_b.

Lemma nd_pure_ge64 : forall hi lo c,
  0 <= hi < 2^64 -> 0 <= lo < 2^64 -> 0 <= c < 2^64 ->
  clz128_mirror hi lo = c ->
  Z.land (Z.land (Z.land (c - 15) 18446744073709551615) 4294967295 + -64) 18446744073709551615 < 9223372036854775808 ->
  Z_to_bv 64 (nd_hi hi lo) = Z_to_bv 64 (lo ≪ Z.land (Z.land (c - 15) 18446744073709551615) 63)
  /\ Z_to_bv 64 (nd_lo hi lo) = Z_to_bv 64 0
  /\ Z_to_bv 64 (nd_clz hi lo) = Z_to_bv 64 c.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_sf_helpers2 ()) [] "#%/wp%1p%2p%3p%4p%5p'2g0000S10Q!s%$g000NS11g000iS12g001ES13f2O2S14g001cS15f2g002?S16g002\S17g003:S18g003_S19O1O1S1:Q17Q18!s%4!sE&;O1S1<!s2%=O1S1>O1S1?O2S1@O!t@$AQ!s%$g004DS1B!tp%4^S1Cf5f4O2f3O3Q15g006GS1Dg006eS1EQ1DQ!s4$7BS1Ff4Q!to$7_S1GQ!s%&!tQ&HO1S1IO1S1JO2!t|$G!s%~!s%{I!uC%KO1!s$US1L!sKE!s$CS1M!v]&LO1S1NO2g008DS1OQ!xC%PO2Q!sJ+8!s%~!s%r>!urE!s$5S1Q!sKE!s$?S1RO1S1S!ve%bS1TQ10f5!}Z$1Q1Bg009@g009c!v}&UO1S1Vg00:AS1WQ1Ug00:gS1XQ1X!~8%O2S1Y!s1%!s:+!s/$Y!sC&Zg00;GS1[f8f7g00=0S1\f0Q1JO2O3g00>QS1]!sV%Q1]!sh%f1f0O4S1^f2O4i201xi212hii222lon2001120000120121122S1_!tN-0f1f1i231pi241hi252z0!s]&3!s]'4125S1`i261z!sy33126O2Q!uj'?1S1af7!~^%Q1Ff6!u6$S1b!z<$S1c!z?$KO1S1dO2S1eO2S1fO2S1gO3!v{%Q1V!sv%!v=+!s%$!u,30i271l!tz35127S1h!tu?Q13O2S1iO3!t;M2!t636!v2$ji281c!t;68!t;'f6O2S1kO3O2O2pB0126Q1Tg00?QS1lg00@1S1mQ1l!ur4l!#6k$@QS1nf0O1g00@oS1o!vw$af8Q1e!~2&g00ALS1pQ1pf7!v~$9O1O2!#7$$AlS1q!sZ$cQ1NO2S1r!~g&dO2O2!sM$Q!wz+r!s=&!sI$n010!s#$2010!sw$!wj7D!ty%Q!tt%Q1MQ13!s`00!sJ$f!sy$!t&%!wA-kQ!v;'i291b!v@$9g00BJS1s!t74af6!yq'!yt$5!yt&t!yt&u!uY&v!u=$S1wO2S1x!sC&yO2S1z!st'!sq'u!sQ&{O2S1|O2S1}!u[93!s+$|!ss&~O2S20!uC&S2!sU0f5O2S22Q22O3S23O2Q1T!sr-xO2!s4$BQ1Vf0!vs$!um,eS24!vl$!sU&O1S25Q25Q1xQ1|g00CBS26!sH%pB1000Q25O2Q!s\&0!uO$O1!s,+wQ1{Q!sW&0!sW&!sB%!te&0g00C\S27Q1tQ1@O2S28!sT$B!s+$DQ1Df0!vu$!vG$!s5&dO2!u+&6!sl%Q2!yW$28!wH%29Q1?O2!so+f!sq$27Q1b!t3&:!sk:28!s`1!t#':!tR&?O2f0!s]96Q!#A#%=O1S2;!z&%!sm,f0!t$%27!st$?!tL,g00D<S2<!sA$!v#%!#;l$RO1O1S2=O!#;~$QO1S2>!tT&g00D]S2?!vH'?Q13O3S2@O1S2A!u3,!uk%!sj$2>O2S2BQ1Eg00E6S2CQ1?g00ESS2DQ2B!tc%!tp%!s3'O3!w|%g00F0S2E!s@'Q15!zR$?O2S2F!zo$2Q13!t@&27Q1Ff7!|,%2G!tM$S2H!tP&I!s]&J!sm%2J!t:&!t8,WS2KQ!sN&!t8$!uT$2S2L!t8$!s7$!t8/8!t8&M!t8&N!t8&O!t8&PO2Q12Q2P!sm$!t8-G>S2QQ!sN&Q2@!vV'D!t&,9!t&&R!vc/S!ti&3!v>-GdS2TQ!sA'!sr,!tv-:!sr&U!sr/V!sW&V!sr'!tM$!s<&!sg2;!sg&W!sg,!sN,<!sK&<!sK&X!v+&Y!t/&!y+-1Ff=!sL&Z!sL&[Q1EQ!y%$!tN$[!x|/[!x|2Q2E!s;'Q!xl51Ff>!t'$!t$&\!wL&]!x^&]!x^0Q2KQ!sI&Q!xN51Ff?!sr/^!sr&_!x@&_!x@0Q2QQ!sI&!x;31Ff@!so/`!x03Q2TQ!s<'!x'21FfA!sb/a!sL&a!wx0a!wx21FfB!w&&!}7%S2c!ws/1FfC!sF&d!sF&eQ!~/+2=!~/&fO1S2g!~E'FfD!sZ&h!wv&2=!tL$h!si$!wv&!s3%S2i!wy,S2j!w|$!sA%!}u&!sL%k!x/01FfE!t1&l!sG&m!x#&m!t2&!x#-l!su+!u#%2!x/&2=!sr&F!sr&n!sr&o!x#&o!x#5!sI%Q2f!x#,1FfG!sg&p!t8&!ww1p!sZ3!tC$H!sZ&q!tC&rQ2q!wr0!s?%!sW,I!xM/s!wg%f0!|n%!wY,>!wY&tO1S2u!#9Q%1!wN'>Q2Df1!sZ$!wM$!s2+!|D-!s:&!wE'!~^$v!wE/f!~t'w!vt&w!sk&!w:+!sH&!sC$>!w90>Q27f!s|'x!w-&x!w-3!sH&Q2t!w,+f4!sy&!vz/!s;'!sN,7f5!s9$f5!vj-!s:&!sG&6!s3'g00HJQ1!#;/$S2y!#8~&:!te%!#91'z!s?'@!tq'!zm'{!sN':O2S2|g00I2S2}g00IN!t#%f1O3pB0000i2:2HapB012:S2~Q2|Q2}!sf'!t$/12:S3!#G~%!s%2g00J2S31g00JRS32g00K>S33g00KjS34!sI%LSS35!s1%M<!s_$O!#Fn%S36g00M]S37!sF%NFS38Q!s%4g00NeS3!#W#$3:O1S3;O1S3<O1S3=O1S3>O1S3?O2S3@O3Q!tH$Q!s{$Q3<O2S3A!s:'5!s+$6!sC'8Q3!tX&BO3!s;'9O2S3CO3O3O3g00ODS3DQ!uD'P0S3E!s1&YS3F!uG$?O2Q3CO3S3G!tK18Q3?O1S3HO2S3I!sB'@!t\:=O2S3J!u73;O2!s1':O2S3K!th%!tl&QBS3L!|M$31Q32Q33!t4=A!t%,BQ!uX'Q!uS'Q!u3,!sX+IO3S3M!t^1>O2S3N!s:'J!s/'A!s]-!tq-O3Q!tn%g00QnS3OQ32O1!u3&RNS3P!s7$g00RnS3Q!sh$!s+,g00SLS3RQ10f3O2f7g00SjS3SQ10O1O4f2!sT'!sI$5O2S3Tf7Q!sG+O4f1!sw/!sO&4O2f7!s2&7O2S3UO4f7!sI06O2S3V!sr1O4g00THS3W!s9$g00TfS3Xg00UJS3Y!s;'V5S3Zg00VTS3[Q3[g00W4S3\Q3XQ!sL&Q3ZQ!sB$Q3\g00WTS3]!sB:X8S3^!sB;\S3_!vF%YGS3`Q1!#7$$S3ag00YjS3bQ!s<%13O2S3c!u8$ZQS3dO7O6S3eg00[1S3fQ3[O1Q!t79Q!t2'[SS3g!st$8Q1G!s+$!}K&h!|T%iQ3bg00\6S3j!sY%\YS3k!vt$aQ!sb&G!se'!sb&l!sb%mO3!sH'!}j$nO3O4Q!tw$8Q!to+!v`8!s=<!uE>Q3cg00]<S3o!vA'?O2S3p!tC&S3q!tD'g00]cS3r!t2Z^GS3sQ!vW,!#3x%t!t7&!shBtQ3oQ!td+!v'_]!u6VpQ3bQ3c!tL'6S3uQ!yCGQ!xy$Q!xt$Q!xo&p!xo,!yF'vO3Q3t!xWf!wr+Q!wmYQ!wh,9O2S3w!xt+x!saBw!wfl!vxKn!vx?1;!vx%yO3Q3w!vx8!uECbQ!zZ+O8!s$'g00^n!s_,\O2S3zg00_Pf0f2Q26Q1lQ1mO2S3{Q1BQ1lg00`Bf0f2O2Q1mO3dg00`n!tu$3f1O3O4S3|i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1pB012>i2?4__x!#`4$?i2@4__x!#Ux$@i2A4__x4!s4$Ai2B4__x5!s4$Bi2C4__x6!s4$Ci2D4__x7!s4$DQ1!#@z62tg00aMS3}!#BJ%3~!#FJ%5!#FJ'f7O2f3!#F:-!#OM+f3O2Q15f3!#O-1@Q!sx+4!#Yo&7!#Pd'f8O2S41f4!s{:4!s{%4!s{1!so141f5!se-!u'&f6!s8'!s+>12>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$Df0f4fBf:fIf3fAfHf9fFfGfMfNO<i2E7__arith!x/$Ei2F7__sat19!s7$Fi2G!s7%20!s7$Gi2H2r2!s2$Hi2I2q!s2%Ii2J3H18!s3$Ji2K3H17!s3$Ki2L3H16!s3$Li2M3H15!s3$Mi2N3H14!s3$Ni2O2r1!s2$Oi2P2q!s2%Pi2Q3H13!s3$Qi2R3H1!tA%Ri2S3H1!sM%Si2T3H1!ts%Ti2U2H!u8%Ui2V2r!s>%Vi2W2q!s2%Wi2X2H!t~%Xi2Y2H!t}%Yi2Z2H!t|%Zi2[2H!t{%[i2\2H!tz%\i2]1r!s1$]i2^1q!s1$^i2_2H!tw%_i2`2H!tv%`i2a2H!tu%ai2b2H!tP%bi2c1H!s1$cQ29g00ajQ28O1O6!#a0&dO2g00cSS42!s@/9!#ap$42Q29!s;%ug00e;Q1tO1O6O8O8Q1zg00f\Q1x!sH%sQ21Q23!#`o%13!s+$!#e9,!#eQ&!#a>%26!sA$iO2Q20g00hCQ1~!sp$!s@%22O2O4O4!#k+7Q1nQ1mO1Q!#j{'7Q1{O!#v/&pQ1pf6!#jv+S4!#g1$qQ1v!#ji2y!#jR4}!#jR?!tG&!#jS6~O!#jK'23O2O2eg00heS44!tb$DQ1F!tP$?O2S45!#hf$46!#iE$47!#C%$48g00iB!#6A$Q48Q1m!#kB%0!sk-r!sk&9!sk&!#er$S4;!#QG-!s[%!t#%3!sw'4Q!sK%!#7:$!sP%g00i]!sO&2g00j=S4<!sb$6Q27Q45!#U<$4=g00jYS4>!tR$!#lA$t!s2$@!w3/?O2!#fy+!#d^$l>S4@!#8e'lYS4A!#R/&!tV$S4BQ2z!#59&zQ4B!th+m6S4C!sS+3{O4S4DO3O4!uV'=Q46O3g00mVS4EQ!#WG$49!#WU'!vZ'!#i|%!v@&!zC$!u\%1rQ27Q1c!#G`$4FQ4>!s4$;Q!u&'Q!t}%2;!t}+G!#V}&;O2S4H!#6y&HQ4G!s2'C!sY+!u'%I!u'/FQ1rO3Q!t~+1DQ2G!x;&J!#Uu'!xe+!#Yi$!#j,&=!{$&!uA54JQ2HQ4>!ss$?Q!vG02HQ4J!tB,N!t/5!#k9$!u|%K!t:D1DQ!$+f&Q2M!u2&L!xh&PO2S4!s;'N!wX$!#h8%4O!v~$!s`-!yG-P!yG$!u-14OQ4NO!#3_'!tD/R!~+&!tA,P!s8&0Q15f0Q1S!#wj&f4!tS$P!tS&Qf0O6Q15Q4Q!sK$!uJ-DQ2U!u/&R!#p&$4S!sb$R!v9&TQ4>!s4$;Q!xC1TQ4S!tw0DQ2W!sq&U!tt&0Q15!w4$Ef0!uf%!w%%!tw,1!t;$U!t;&V!tw'!sZ$Q4V!s[2!u/,2X!t9&WQ2Y!xr$X!xr5YQ4W!tq/2Z!vO-!t2'K!tg<[!t\1!#i_$!zl%!td1!#rE%D!yo+Q2\!sO&!ym'S4X!#r`&!#z`%!#t%,!z'+g00n2S4Y!sf'S4Z!}1'\O!#^W&!t#%!#ee&2`!s7$!#^\14[Q4Y!u''^!u',S4\!t]&]!si&4!t#-!s?$^!#fi,!sf%a!uk2!t:3_Q2yQ2{Q2~Q30!tF$!uz%c!uz,S4`!vN&!tC%`O2Q!t80!sX%i!vT2!t81g00nc!sT-7Q!#j7%!w24a!w^&!t;%a!s1+1SO2S4b!tF'!ww/m!sk4c!sU$!tQ1Q4Y!#jA+!sk%h!uA0o!sV22<Q!so&!#gN+1S!#gN$4dO1!zi'!tV+o!tV4e!#GI&SQ2DQ4e!te&Q27!s3'S4f!#q20!s>$Q!yf$oTg010:O2S4g!#dz&SO2e!#>5%!v@%fO2!~}$f!t&&g010`S4hg011<S4i!w;1!#jr$S4j!zb&k!#6<-!t]$leQ4l!#o&$!sX$r!uK2Q!#no,!sG$s!sq&m!yD&n!#n{/4!#lh$!uj&!#m@%4o!uj2nQ2=Q4gQ2keS4p!uV0o!uV&o!sn'4hQ4i!uI,1FfJ!#lP+!tZ&q!wK/reQ4r!#vA+K!#l~,4!u3%Q!#l`&!sI&L!sI/t!#ls-Q4t!}j&!uF$!s3%S4u!uF2tQ2>!uF$veS4v!uF0u!uF&u!sn'!uF%!tG%M!u@4weQ4w!#sY%N!sD/!#s=,O!#oy$4x!w@1x!w@/!s3%S4y!tx2x!w@$!w91y!tq&y!w93fP!v7/zeQ4z!ti$E!wR,Q!u82!#6n,!u%,!sV-R!sV7S4{!uA1{!uA/!s3%S4|!uA2{!uA6|!uA&|!uA2!tP-S!u$<S4}eQ4}p-0!s%%!u2$!s%@!#iQ2!#j{'!s%;HO1O1S4~O1S50!$=~/51O2!sm'M!#jI<NO3!#i=,!tI-CQ!#mA$!#jS'E!s+$FQ10!ub%3CO!tv:5!tP&2O!tR-!#lq052O2!se250!#ln'4~O2!#jt1O2S53!v>&!s/9!#k7+!s]%!#k6$Q!#k13Q3Tf2!#ir%9O2O4f;!s?'Uf3!s?&;!#NS$!#jr2Vf;!sG&:!s`1!s:$8O2f4!#je0Q!#j`%!#^J;!#`Sa3lO2S54!#]\%g012`S55!sc7f=O6O7!#e%~!#e%2!#kk$=O2S56!#e4257!#`5I!#a4$n!#i0&P!yM%!#aM056!#hC,HO1!sJ$54!#eDN!#dzbHO2S58!#dz&59!saA58Q3oQ56!#dz'!w]Z!vdJg013DS5:!u+$!t~%;O2S5;!vt'JO2O3S5<!vw7mO3Q58!vj~!vj-n!#m@HnQ3oQ3a!v\c3e!zBI58!#hV3!#rA'8Q!#r4$O3Q!#q~P!vC]y!y|+=!sVBy!y|~!y|5Q!yw&nQ3pO3S5>!yd7vO3Q3y!vG~!vG-i!yd'!#5g9>!#5g~!#5g;1SO2S5?!#5g1!#5dIy!vr4?Q3wO3Q3i!#y;~!vr+5<!}X+!t1B!srF!zW'S5@!su+59O8!u7\5=!teg?!uY4x!tb^!t@G>!vsJ!vF/=!tbH!}e@4!~}$?!x@K!}?\5;!}?B?!}?1!sx@w!|G18!s$?Q3zQ3|pB212;!s+$<!s+$=!#vS$!#vK$!#vC$!#v;$!#v3$!#v'$!#u{$i2d4__x8!s4$di2e4__x9!s4$ei2f5__x10!s5$fi2g!s5$!#wY$gi2h4__p!s4%hi2i4__p!#\O$ii2j4__p!#[?$j!#J=M11Q14f;O2Q2f!#vO+5!$HK&1Ef6!#b9%!#Lk%f<O2!#vT/!#vQ'5O2Q15f5!#LF&!sk,!#Qf'=f=O2f7!sd78!sd%8!#Q:&!#xt'9!#RK'f>O2f:!sc7;!sc%;!tI5Ff<!#jI%!tP'?O2f=!sk7>O2fDO2Q4d!v#+!tQ&?!#Y&'f:O2f@!sd/!#ZG$W!#ZU,f?O2S5B!#ZW/!s?%@O2Q!#[v&f=!#Zz1!sp%!$Io$!$L:$!sw+C!sQ35f?!#]&%1Q5BfKO2!tx,!#o''!s+z!#zyI!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$jf!uG$UQ1@!#Rx$!#Re&!#Rn+U!#VL$5C!#Ir%D!#W0$5E!#Z~$5F!s>&G!#;Q%H!v;&!#eB&5E!#Tr$5I!sO&J!#Sb%DQ!s9&!s1$C!s1,!t0%!s1$!t'%Q5HQ5GQ5EQ5DQ5JfU!sB$!t?%f2f3f5f6f8f9f;f<f>f?f@fAfBfGfROMpB212E!#Zm&D!uT3T!#UD3!#^>/!x@$e!sj$Q!s+$R!s+$S!s+$T!s+$U!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$_!s+$`!s+$a!s+$b!s+$ci2k6__sat!#{d$ki2l!s6%!#|>$li2m!s6%!#|Z$mi2n!s6%!#|v$ni2o!s6%!#}:$oi2p!s6%!#}V$pi2q!s6%!#~2$qQ1pQ4X!#|-%13g!s3%Q4ZQ4[Q4]Q!#g#4!$QG%!|z'b!#dQ/iO2S5K!zb/Q2eQ!$PM,!#Yv'5K!y$$i!#3'&!#]|%!$PE%5LeQ5LQ2<!#dc'!#_h'4j!#_V0j!#^f'k!#[61jQ2>Q!#_D1k!#[6%k!#_D1!#cL$S5MeQ5M!#]J%4m!#]394q!{$&N!#\t/5N!uC'27!s3'S5O!td1!s>$!#\t15O!td%5O!v+1!#\t$!#bb&!#\e+5PeQ5P!#X`&!#XX+!#W?$!#W9+!#GjE!#F1$dO2!#>d'!#<A8!#5g&dO2S5Qf!$&v$EQ5Q!{r%!{NT!s+$k!s+$l!s+$m!s+$n!s+$oO3O6i2r2K!$+F$r!sZ-!s26Q4Lf0O!{g%cQ1DQ4JQ1NO2!s;-4:!s3,O4O6!$&k7g014PQ1\g0164Q1\!$kj&5RO1S5!$`&$S5TO1Q1og017VS5U!$n;$5R!v8&VO2!|`$3Q1Dg0197Q5SO1!$'++5U!$l&$5S!s:&!$&X0O!$';:g01:XQ!tJ$!si$5VO!$nO,!$'&%!s]4!$ru-!$rr'ZQ1[f7f6Q5RO3Q!$w=+^f7O4!$vu75WQ1`!$tE:!t}7!tF-5WQ!$u%<!$tv>5WQ1j!$tM922O!uh'Cf7f6O2f1!xB4g01<9!sD%!tv9g01=\!sG,!t[2g01??!sD+!t@+pB012ri2s1E!s1$si2t2Hc!s2$ti2u3Hlo!s3$ui2v3Hhi!s3$v!s+$!#E<$!#DR$1o").
Qed.

Lemma nd_pure_lt64 : forall hi lo c,
  0 <= hi < 2^64 -> 0 <= lo < 2^64 -> 0 <= c < 2^64 ->
  clz128_mirror hi lo = c ->
  9223372036854775808 <= Z.land (Z.land (Z.land (c - 15) 18446744073709551615) 4294967295 + -64) 18446744073709551615 ->
  Z_to_bv 64 (nd_hi hi lo) =
    Z_to_bv 64 (Z.lor (Z.land ((lo ≫ 1) ≫ Z.land (Z.lxor (Z.land (bv_swrap 32 (Z.land (c - 15) 18446744073709551615))
                                                                 18446744073709551615) 18446744073709551615) 63)
                              18446744073709551615)
                      (Z.land (hi ≪ Z.land (Z.land (c - 15) 18446744073709551615) 63) 18446744073709551615))
  /\ Z_to_bv 64 (nd_lo hi lo) = Z_to_bv 64 (lo ≪ Z.land (Z.land (c - 15) 18446744073709551615) 63)
  /\ Z_to_bv 64 (nd_clz hi lo) = Z_to_bv 64 c.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_sf_helpers2 ()) [] "#%o2p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10Q!s%$g000NS11g000iS12g001ES13f2O!s2$cS14f2g002?S15g002\S16g003:S17g003_S18O1O1S19Q16Q17!s%4!sE&:O1S1;!s2%<O1S1=O1S1>O2S1?O2O2S1@Q!s%$g004DS1A!tm%4^S1Bf5f4O2f3O3Q12!t5:!s%~!s%a=O1!s$SS1CO1S1D!sPE!s$?S1EO1S1Fg006GS1Gg006eS1HQ1GQ!s4$7BS1If4Q!x@$7_S1JQ!s%&!wz&KO1S1LO1S1MO!w>%J!s%~!s%{L!uC%NO1!s$US1O!sKE!s$CS1P!v]&OO1S1Q!|j$8DS1R!y4$S1SO2Q1PO!}'%8bS1TQ10f5!}Z$1Q1Ag009@g009cS1U!sZ&VO1S1Wg00:AS1XQ1Vg00:gS1YQ1Y!~;%O2S1Z!s1%!s:+!s/$Z!sC&[g00;GS1\f8f7g00=0S1]f0Q1MO2O3g00>QS1^!sV%Q1^!sh%f1f0O4S1_f2O4i201xi212hii222lon2001120000120121122S1`!tN-0f1f1i231pi241hi252z0!s]&3!s]'4125S1ai261z!sy33126O2Q!uj'@oS1b!{6%ALS1cQ1cf7!w3$8O1O2S1d!sC&lS1e!s1$1@cS1fQ1UQ!#47$g!{w$If6!uo$S1h!wR$S1i!w\&Q!x,+NO1S1j!#4\$k!s=&Gg00?1S1lf8!sn$iQ1jO2S1m!s_&S1n!sW%oO3!x<%Q1W!u4%!wS+!s%$!vC30i271l!v835127S1p!v3?Q1lf7Q1mO2S1qO2S1rO3!tEM2!t@36!wR$si281c!tE68!tE'f6O2S1tO3O2O2pB0126Q1Tg00?QS1ug01AJS1vQ1u!u|4u!#89$@QS1wf0O1Q1bQ1nQ1cQ!x'$Q!w~$!vx$QO2S1x!w@&!wO$O2S1y!sE$!uk$GQ1x!s@&!sL$n010!s#$20101O2Q!wM8G!tR%Q!tM'PQ13!s`00!sJ$q!}[&O2Q!vr/tQ!ul'i291b!uq$9g00BJS1z!t71b!tx0!z4$5!z4&{!yD&|!yV&}!yV+~!v$$cf6!{<-20!v7-|!v7%21!v7,S22O2S23O2S24!y/,!tN%cQ!se0fQ1gQ1|!{T/S25!sm&6O2S27!s;&8Q1~O2S29O2S2:!vg9P!uY&6Q1}O2S2;!sb&<O2S2=!tY+2;O2S2>O3S2?!sj/f5O2S2@Q2@O3S2AO2g00BeS2B!wf$!sK&O1S2CQ2CQ24Q!w1$CBS2D!sH%pB1000Q2CO2Q1TQ10Q27!s@$A!s+$yQ1bf0Q!}K$3!zd+!sA$bQ23!uW$!sU+f!s<$1k!sU1!tZ&!sX&!zm%27O1Q1~Q1~!sE-0!tZ&1b!t'&27Q!tu&!sD,!sJ+O2!sa-cQ20O1S2EQ2EQ22Q26!s`+!uW'E!uW'g00C\S2FQ1{Q1?O2S2G!ug-!xU&f0!y;$!y8,!xo2f0!xn/!|Q%!v>12F!yA&2GO2S2H!t:&I!t:5!sQ$h!sF&J!tF,S2K!tI-f0!s;&L!t<;!sr%G!{D&M!sU&NQ1>!wj2!tF$!tn,JO2!tK$!sW&O!t-=2I!sJ&P!s{1Q2FQ2K!s:$f0!s`52GQ15Q!#Fp%<O1S2!tp$RO2S2S!sk1L!t#%2FQ2O!s1$!z43I!tY$H!sz$6Q1CO1S2TO!#9f$DO1S2UO2Q2TO2S2V!t%0!ui%2JQ!tF%W!x#&!t<&!sD$f0!u~,!tK:1PQ2S!up1f0!sR$S2X!t5,!tu,J!t[$Q!te-Y!xX&Z!t6CFQ2V!sR&[!w32!sH&W!u8+X!si'g00D<S2\!sk-!{P%!#I|$EO1O1S2]!ta&!sf&g00D]S2^!zW'>Q13O3S2_O1S2`!s<'!sw/hQ!sj-S2aQ1Hg00E6S2bQ1>g00ESS2cQ2a!uV%!x@%!s3'O3!}K%g00F0S2d!s@'Q14Q13!vl&eQ11Q12Q13!ug-!tK%If7!#8T$2f!tU$S2g!tX+h!se&i!su%2i!tB&!t@,WS2jQ!sN&!t@$!ud$2S2k!t@$!s7$!t@58!t@&l!t@&m!t@+n!t@&oO2Q12Q2o!su$!t@-G>S2pQ!sN&Q2_!x5'c!t239!t2&q!v{1r!ty&3!vV-GdS2sQ!sA'!sz,!u-4:!sz&t!sz1u!s_&u!sz'Q2cQ!s<'!so8;!so&vQ!yT3!sV$!z/-!{c,!s_$<!s_&w!vX&x!{x2!s=$!{/+!z+4!st2=!st&y!st&z!st9S2{!sZ$b!x<$cQ2{!zG/{!zG2Q2d!s;'Q!z7;!tV2>!tV&|!tV&}!tV;~!y5%30!z+%30!zO0Q2jQ!sI&Q!z?;!tH2?!tH%31!tH%32!tH:3!|X&34!zW%34!zW0Q2pQ!sI&!zR9!tE2@!tE&5!tE&6!tE;7!zm3Q2sQ!s<'!zh8!t82A!t8&8!t8&9!t8;:!sz%3:!{'/!s<'!t2AB!t2&;!t2&<!zS?!{F+!sh/C!sh&=!sh&>!sh7Q!#6R'2]!#6R$3?O1S3@!{L,!sz/D!sz&A!sz&B!sz2S3C!{<&2]!ub$C!tv'2F!s3,!{</!s;&!#6X%!s|%D!{G3!tQ/E!tQ&E!sS&F!tQ4G!s@&H!{7&H!tE&!{7,!sI&Q14!um&2S3I!{B&2]!tC6F!tC&J!t%&K!tC4L!s@&M!{2&M!{25!sI%Q3?!{20!t5/G!t5&N!ss&O!t54P!u/&!zz1P!t$3!u74H!t$&Q!t$&R!t$4S!sj&S!zj0!s<&!sz8I!sz&T!sz&U!yw8!zZ&!s['J!s[$!sX&V!sX/!zG+U!zG&WO1S3X!zG'!sg'K!sg/Y!u3&Z!z4'U!u+$Z!#8L&2F!s3,!z40!s;%!z4'UO2S3[!z41!t>'L!t>/\!t>&]!sZ&^!yy&^!t2&!yy-]!t0+!uG%2S3_!yy'U!t00M!t0/`!t0&a!t0&b!yf&b!yf5!sI%Q3W!yf-!sz'N!wb&c!wK%!sz%d!ta&!yS1d!sm3!ti-O!sm&e!tl&f!sp&!#@]$Q3g!yC0!s<&!sj2P!sj&h!tY,!sN,\Q1IfQ!sH&i!zA&!#4'+fR!sA&j!#3]0j!sP$!xO&!s3%S3k!xR2!s>%Q!#3U3fS!s{&!#Aa%3m!x4&m!s|&!x4-!sI%Q!~|4fT!sj&n!sj&!#B;%3o!wn5!sI%!~V2fU!sg&p!sD%!w[2p!sZ3!tC$V!sZ&!#B^%3q!wE0!s<&!sT+W!yn,!w2%f0!w}&!|c&f1!|E/f1!|D,!s2+!vo-!s:&Q!|71f!x;%S3r!vc&r!{q3!sH&Q!{e1f!},'s!vW&s!vW3!sH&!{F/f4!{$6!s;'!{#-f5!s9$f5!v>-!s:&!sG&6!s3'g00HJS3tQ19!#?t%u!~t&19O2S3v!u`&!sB%w!sB'?O2S3x!t'%!s+%S3y!sQ'!s_$zg00I2S3{g00INS3|!t0%f1O3pB0000i2:2HapB012:S3}Q3zQ3{!si'?!v#'pB1!sF$~!{w$!s%?g00J2S4!s-$RS41g00K>S42g00KjS43!sI%M]S44!s1%NFS45Q!s%:g00NeS46O1O1S47O1S48O1S49O1S4:O1S4;O1S4<O1S4=O1S4>O2S4?Q!t6'LSS4@!tA&<!to$R!#^&&4AQ!tQ$Q4=O2S4BO3S4C!s_%Q!sZ$Q!sH,<O2S4DO3!sE'!s<%9O2S4E!sY:5Q!u+$2S4FO3!s;'6O2S4GO3!s$'g00ODS4H!t~+P0S4I!s1&YS4J!u%$>O2Q4GO3S4K!t;=>!t;%LO3S4M!sM'!v#&Q4B!s/'D!sh::O2S4NO3S4O!u[18O2!s1'7O2S4P!u4,!u8&QBS4Q!}h$40Q41Q42!t24?O3S4R!t[FE!w&,FQ!vH/Q!vC'Q!u{,L!s/'!t$+C!u21;O2S4S!s:'N!s/'E!t?-!uE2O3Q!uB%g00QnS4TQ41O1!u_&RNS4U!s7$g00RnS4V!sl$!s+,g00SLS4WQ10f3O2f;Q!s2%!vW$XO4f2!sT'!s=$5O2S4Y!sL+9O2O4O4f1Q!t#4!sH&;O2f4g00SjS4ZQ10O1O4!se+8O2S4[!s7%!sZ-!z1$\!sL+:!t3%O4g00THS4]!sm$g00TfS4^g00UJS4_!s;'V5S4`g00VTS4aQ4ag00W4S4bQ4^Q!sL&Q4`Q!sB$Q4bg00WTS4c!sB:X8S4d!sB;\S4e!va%YGS4fQ1!#8t$S4gg00YjS4hQ!s<%13O2S4i!u8$ZQS4jO7O6S4kg00[1S4lQ4aO1Q!t79Q!t2'[SS4m!st$7Q1K!|I%nQ4hg00\6S4o!sL%\YS4p!vi$gQ!sU&JQ1;O1O2O3!s8'!y{$qO3O4Q!tZ$8Q!tR+!vC8!s=<kQ!u3GQ!tk$Q4n!v,&2TO2S4rO3Q4h!sB'!u&2L!t}/!#~|$!#|{'4s!us%t!u7f!xf8!uCB!u:%]O2S4u!u8$i!tU'6S4v!v0Hg013DS4w!sv$tQ!v&8u!x-,!uh%!v/0J!s+$!v/&x!v/%y!v/f!up@ig00]<S4z!{>'>O2S4{!tC&S4|!tD'g00]cS4}!t2Z^GS4~!uc-!#;D$50!t7&!shA50Q4zQ!td+!y4~!y48{!y%351!|3Jw!yt,1PO2S52Q4y!y/6{!y/-!xh%53O3Q50!xmf!x0+Q!x'YQ!w~,8O2S54!y2'55!w|B4!w|k!w6Q52Q4q!w'A1:!w'%6O3Q54!w'8!uPChQ!z{+O8!s$/g00^n!sc,bO2S57g00_Pf0f2Q2DQ1ug00@1S5!vn$9Q1A!s9%`Bf0f2O2Q58O3dg00`n!t~$3f1O3O4S5:i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1pB012>i2?4__x!$$M$?i2@4__x!#nG$@i2A4__x4!s4$Ai2B4__x5!s4$Bi2C4__x6!s4$Ci2D4__x7!s4$Di2E4__x8!s4$Ei2F4__x9!s4$Fi2G5__x10!s5$Gi2H!s5$!t\%H!uP$!s%@3Wg00aMS5;!#Js%5<!#Ni%9!#Ni'f;O2S5=f3!#N\,!sM'Q1Hf:!#Si$1HQ5=f8!sK-3?Q!s~,>!#Sj+9!sW+2bQ2]f:O2f7!#Oa-!#h?+f5O2Q14f5!#gJ1_!t$-!#Qi&1IQ1Pf9O2S5@!t'&1>f:O2S5Af6!t-:6O2S5BQ14f6!t11!s}+!ss%5A!tq0!vB%7f8!s8'!s+J12>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$Hf0f4fBf:fIfAfPfHfWf3fOfVf9fGfNfTfUf[f\OBi2I7__arith!zd$Ii2J7__sat29!s7$Ji2K!s7%30!s7$Ki2L2r4!s2$Li2M2q!s2%Mi2N3H28!s3$Ni2O3H27!s3$Oi2P3H26!s3$Pi2Q3H25!s3$Qi2R3H2!sg%Ri2S2r3!s2$Si2T2q!s2%Ti2U3H2!s3%Ui2V3H22!s3$Vi2W3H21!s3$Wi2X3H2!ts%Xi2Y3H1!u9%Yi2Z2r!sY%Zi2[2q!s2%[i2\3H1!u$%\i2]3H1!u$%]i2^3H1!u$%^i2_3H1!u$%_i2`3H1!u$%`i2a2r!tM%ai2b2q!s2%bi2c3H1!u$%ci2d3H1!tA%di2e3H1!sM%ei2f3H1!u$%fi2g2H!u#%gi2h2r!s>%hi2i2q!s2%ii2j2H!t~%ji2k2H!t}%ki2l2H!t|%li2m2H!t{%mi2n2H!tz%ni2o1r!s1$oi2p1q!s1$pi2q2H!tw%qi2r2H!tv%ri2s2H!tu%si2t2H!tP%ti2u1H!s1$uQ1eQ2[Q1PO2g01AjS5CQ2[Q2\!#|j&!#dg+1?!#dg$5DO1S5E!#X\&Y!}3'?Q2cQ!#}t%O2Q2Z!#sf1!s@%Q3x!#kE;2f!#XH$5!#k;35G!s@&!#k;%5!$+}$!#_2-!sI&Q14!tx&2S5!#_=&1?!t94l!sw&!$$-35K!s@&L!#\$$5L!#_Y3!sI&Q5D!#_Y-!t'-q!si&M!t'4N!ts&!#_u/!s<'!sv,!t{2t!sv&!#kw35P!s`&P!#`9-!s<'!sp6v!sp&Q!sp2!sW,!#jk&2w!s:%!sN,!#jK12y!sr&!#l[$S5S!#`}-Q5S!#`8%Q2F!s3,!y$/!s;&Q!#j972|!t+&T!t+&U!#PE$5V!xp&V!sx&!xp-!sI%Q!#j#731!sv&W!sv&X!sv&Y!xU&Y!xU5!sI%!#ix535!v:,S5!#l[&!xB1Z!sc3!tX+8!tX&[!sf&\!sP%5\!x20!s<&!s`0;!s`&]!w\-!wz%3=!xw&!}N'3A!}N03A!sF$!wT%!s3+!wT/!s;&!}V33E!tB&!#nJ%5^!sb&!w>,!sI&Q!|}23J!s`&_!w$&_!#i24!sI%!|W03!|183!|163Q!u$&Q!vW/!s<'!sJ&T!s4+3uQ3yQ3}Q!#cs$!#[I%Q!#[@%!#Y=%1O2S5`Q!#Y5%!#O~pQ4zg01COS5aQ!#L3+9O2S5bQ1VO3S5c!#N{'!#K#@!#JGH!su+O7S5d!#HY,!s3$57Q5:pB212;!s+$<!s+$=!#FX$!vO$!xx,!v6%eQ14f!|V%O2S5f!w;&!s/'!#A#$f0fAfFO!#9y$Ii2v!#?_$!#<\%vi2w!s7&!#:}$w!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!#Hk$g!s+$!#@p$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#I=$!#;o$!#<$$s!s+$!#IF$uO2O6Q1eQ2S!$9D$5CQ2SQ2\Q2GQ2RO!#y--R!#;E%gO1!s9'J!#5H&RQ2c!$;b&O2Q2W!#;B1!s@%!#lL%2RO2S5h!|u05F!s=&!$6v%5i!sr&!#55,F!sk+!tZ%2!#5=&R!sh$!$=0%5j!|}&j!#5#4!tU&5g!|},5M!s|&!#4l0M!sP3FQ5O!s:&O!#4V/!s<&!sJ&Q!s4,\!#99'!#>k+y!#>k0y!#4C&5R!vO2y!#4;45T!v9&T!#403!#8{%!#40/5W!u~&W!#3}41!#3}55!#3}75!sP25[Q38!#3u/8!#3g'5]!|D$tQ19Q2QO2Q!#r<'2QO2S5kQ5h!|8+000!#qI%!#qq$2Q!#qq+!#qk$!#qh/2R!#qh0!#4|B!#4r}Q!#4m$5bQ1gO3S5l!#4bpl!#X'6!#4_H!|b%!#4U&!|N0!#4R3<fA!#4R+x6__sat!#I/$xi2y!#4Q%!#GV$yi2z!s7&!#Gs$zi2{!s7&!si%{!s+$!#4Iv2Hg01D2Q2GO1O6Q2Mg00aj!s5'1GQ2PQ1jO2g00cSS5mQ2P!s@+N!$Ll$5mQ2N!s;+H!#Ib%0e;S5nQ2H!s@%|Q5nQ1{O1O6O8O8!$Od&~O2O8Q24g01E]Q1~Q23!te%8g01F?Q20Q26g01Gi!$V,+g01IKf6f3!t5$l>S5o!|K$ug00lYS5pQ13!$VY+Q58O3S5q!#z8&!$Vq'5r!x%'rQ5q!s2%g00m6S5s!sh29O4O4Q5o!|:'6!#5|%6!}Q$g01JjS5tQ25Q1jQ1z!t9'jO2S5!#|}$j!sP$S5vQ!t{'Q!tv&j!tq+wQ5u!ta'uQ5w!s2's!sN,9!tU&!ud%1LNS5x!t''!sl&yQ5v!s`'vQ5y!uO'1LkS5z!sS,!uJ$O3O3O4O6O8Q1zQ2?Q2A!$O|&!#{;$!$Wo,0O!$[m$!$L5$!sM$WQ2>!sG$AQ1Wf0!sE,9!xN$WQ2>O!$Xo'<!wu$f\Q2;!z%%=g01MKQ2<Q5tQ2;Q1P!vZ-PO2S5{!vZ$!#K3$S5|!vZ4P!ul+}Q5{!ul'{Q5}!vZ1P!vZ3Q5x!s~'!sg&~Q5|!s['|Q5~!s2'z!sN,!vP'!z^$!uU%@!#uk$Q1!$a85Q1wQ1vO1Q24!$\1+GQ21!$`^?!$\u:!sx0!$`_62<!#>X$>O3Q2AO2O2eg00heS60Q1c!sj$I!tK$>O2S6!$_A$S6!$_D%63!#R/$64g00iB!vC&64Q1vO3!#TP,!sn'1x!sn&5!sn&6!sn&7Q13O3O1!#:^&!s`'!t/%3!#@h%uQ60Q!sR%2!t1$!zc+O4!sQ&2g00j=S68!sd$2Q2FQ6!$Gw%69g00jYS6:!tY$!$bW${!s2$?!~>-6;O2!$ZJ%!zD$>!yU4>!xl'6<Q3!|}'3wQ6<!yU1>!xl&S6=O3O4!uI'9Q6!$mm$mVS6>!|C$FQ65!$3w+!vU,f0!$[o%!v;&!|P$!uR%1xQ2FQ1i!#P<$6?Q6:!s4$Q!t}32Q!t}+@Q5k!tq'kQ6@!t}0!sN%!t}$A!t}/?Q1xO3Q!tx+1GQ2f!x,&B!#OQ+!xZ-!$6E$!$+v%!uL%!u;:6BQ2gQ6:!sx$>Q!vF02gQ6B!tG,m!t48!$ZE$!uy%C!t?F1GQ!$xG&Q2l!u<&D!x]&SO2S6E!s;&F!w\$!$GT%6G!v}$!s`-!y<-S!y<%!xS1GQ6FO3!$[>&!tD/!$j\$!tA/!#;A$!sO$2Q1Ff0O!$mN%f4!tS$!$HW$S6If0O6!sJ%Q6IO2!uJ-GQ2t!u/&!$bG$S6K!sb$J!v;&LQ6:!s4$QQ!xM1LQ6K!tw0GQ2v!sq&M!tt&!tg&!w9$Hf0!ui%!$>2&!tw$1!t;$M!t;&N!tw-!#U{$6N!s[/!u/,2w!t9&OQ2x!xw$w!xw5xQ6O!tq/2y!vO1!t2'C!tg9z!t\42FQ2z!zy&!td-!#:`%!yq,Q2}!sL&!yo'S6P!$cy&!#73%!zS,f0!z00g00n2S6Q!sk'S6R!#>F&}O2!s1'U!s1,FQ3!$<M$!#Gx,000S6SQ6Q!#Y`&2!u,,S6!$J`%6U!si&6T!st,!s?$V!t&,!sf&9!um4!t:1W!#I7/6Q!v#&3<!v#,S6X!|s&!tC%XO2Q!t80!sX%B!vY2!t81g00n!w/-3>!w/4YQ1F!t3,Y!s1+!s<-!wq/3F!sh4Z!sR$!tF1Q6QQ!$T5%!sk&3A!u6/3K!sV22\Q!so&!#4+,F!#Sy$6[!#Sy+!tV+K!tV4\!#Pk&FQ2cQ6\!te&Q2F!s3'S6]!#Pv0!s>$Q2Dg00oTg010:O2S6^!#TW%1FO2e!#>-%!v=%!uE$4Q6]!t&&g010`S6_g011<S6`!tn-O!zL&a!#6,-!tR$beQ6b!$X`+3R!u@2Q!$X,13!#d%%6c!y-&d!#Vu&]!u_$d!|g'2F!s3'S6e!u_2dQ2]Q6^Q3DeS6f!uK0e!uK&e!sn'6_Q6`!tK'!#e>$S6g!w1/heQ6hQ2\Q3Y!u3%!#gB'3!wL'!$RJ%!#cM$!tk%!s3&S6i!#bY1\Q2U!tk$[eS6j!tk0!#X^%6i!sn'!tk%3`!sq&keQ6k!tX$c!v[23e!vE03!uU+3f!tM2e!v:$!v303f!tF%3f!v31!$P5%S6leQ6l!#jL,FQ!$P-&!~W1!x;-!~x%k!sG,S6m!x81m!x8/!s3%S6n!x82m!t|56n!vD&n!x12!tA%m!tb2S6oeQ6op-0!s%/!tr$!s%7!$CD2!$B='!$Dt'PQ4O!$Bm3I!s+$JQ1!$7n$Q4G!$CJ+!$E_'!$Bc7!s{+!si-!~x$4F!$Br5S6p!$E95!ts5S!ts,!sX%!$CJ+!#g'+!$B?94O2f8Q!$B:+8!sD'\f2Q4[!$B}6Y!sW9Xf3!s=,O4O4!#ZFC!#YD7g012`S6q!sB7f:O6!#ZfAm!s+$sO2S6rQ4zQ4u!#Yl'!$5'Z!$=&H!$2^&q!#iu&S!$<a$!$=,4nO3Q6r!$6lN!$6JbKO2!#]a&!vw:;O6!v?F!tV]q!tNB<!tN~4~Q56!$9?&6s!tQ;=!tQH!y:bw!y:'{O3S6t!y56!$<{$6!y5e!u]:>!|QDyQ!$C$+FO2S6!|Qe!$A@U6!$GC2!$;uI6!vr36uQ54O3Q!$F^~!$F^%Q4~Q6t!#g\3!sr\!#4k'!sr+6sO8!u4F!vwC~Q6r!tu4!wkV!$@'$!wk-!$@,0!s$%!#iU@!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$Ei2|4__p!#M4$|i2}4__p!#Ne$}i2~4__p!#a;$~i304__p4pB0130i314__p5!s4$1!#>ZJ11f8!#k5%!#?_$!$=P+Hf5!#Tc%!$=P&9O2!$>U/!#yT'4O2f;O2Q11Q5Bf=!s0%!sA%8O2f?!s~0If!$d9$!s~,<O2f:!s~0fBQ14f;!#Ix&6[!$>?'!#PR%<!#JJ'!t0$=!sd/!#Lm$If;!t5$!#K|,f>!#K{112Q1Ff:O2!s|&:Q13O3!t:+!s+b!$><T|!s+$}!s+$~pB113!sn$31f0!#PF+!#S|+F!$l7&S6v!#Gu%w!#K%%x!s>&y!#53%z!#E7%!%+e$!s1$w!#E+%4Q6!%-R%!t1+1HQ6w!#Fa%{!sp&|O2Q2cQ!s6&!s1$!t3%Q6zQ6yQ6wQ6vQ6|!s@$!tE%f2f3f5f8f;f<f>f?fBfGOG!{}$I!#}/,!#QT-o!#Mb2!#Q}$3O3O1!$#3$!$#E@!#qn@!#qb;i32!#sI$3pB2132i33!s6%4!s6$3i34!s6%5!s6$4i35!s6%6!s6$5i36!s6%7!s6$6i37!s6%8!s6$!$=x$xQ1cQ6!#rN&13g!s3%Q6RQ6SQ6UQ!#VT4!%&~%!#LC&;!#T1/BO2S6}!{70!$2h$!#K~0!$2h'!#M^%A!~I'3B!$2`3!#K`,6}Q14Q3B!#KX0!%%N&6~eQ6~!t>$K!#PP2O!#PP0O!#O`'a!t>2OQ2UQ!#P>1a!zQ&a!#P>1!#Sk$S70eQ7!$:D&6c!#Nf96g!z{%71!uq07!#5<'2F!s3'S7!$5^1!s>$!#N^172!td%72!v+1!#N^%Y!#N^273eQ73!$3i4!#JV$!#JP+!#;bE!#@/$j!#FY+!#9]9Q5uf!#{5$IQ5u!|#%!{mT!zk$2!s+$!{o%!{e%!{[%6O3O6i382K!sH%8!sZ-!s26Q6Df0O!$FN$uQ1GQ6BQ1QO2!s;-66!s3,O4O6!#rF7g014PQ1]g0164Q1]!%Qx&74O1S7!$P8$S76O1Q1bg017VS77!%RO$74!#pD$78O2!%Q<'g0197Q75O!#s-&O2Q77!#sB$7!%Q<$!#s=10O!#s=:g01:XQ!tJ$!si$78!sw&!#s+-!s]4!%X\-!%XY'[Q1\f!sj$4O3Q!%^D+_f7O4!%]|779Q1a!%Z69!t}8!tF-79Q!%Zr;!u2$!s_?s!%Z492@!%W<$eQ1Bf7f6O2f1!xB4g01<9!sD%!tv9g01=\!sG,!t[2g01??!sD,!t@'pB0138i391E!s1$9i3:2Hc!s2$:i3;3Hlo!s3$;i3<3Hhi!s3$<pB012!$Y_$!#B?$1o").
Qed.

Lemma clz128_hi_nz : forall hi lo, hi <> 0 -> clz128_mirror hi lo = clz64_mirror hi.
Proof.
  intros. unfold clz128_mirror. replace (hi =? 0) with false by (symmetry; apply Z.eqb_neq; assumption).
  cbn. apply Z.lor_0_r.
Qed.
Lemma clz128_hi_z : forall hi lo, hi = 0 -> clz128_mirror hi lo = Z.lor (clz64_mirror lo) 64.
Proof. intros. subst. reflexivity. Qed.

Ltac nd_tail FR ST E clz sh n32 p sp :=
  let K2 := fresh "K2" in
  if_cases K2; zify_cond K2;
  [
    do 5 (zstep; fix_lit_store); do 4 zstep; release_frame FR ST (bv_unsigned sp);
    subst n32 sh;
    let E1 := fresh "E" in let E2 := fresh "E" in let E3 := fresh "E" in
    lazymatch type of E with clz128_mirror ?hi ?lo = _ =>
      destruct (nd_pure_ge64 hi lo clz ltac:(zrange) ltac:(zrange) ltac:(assumption) E K2) as (E1 & E2 & E3) end;
    match goal with O : rw_cells _ _ p _ |- _ => rewrite <- E1, <- E2, <- E3 in O end;
    finish
  |
    do 16 zstep; release_frame FR ST (bv_unsigned sp);
    subst n32 sh;
    let E1 := fresh "E" in let E2 := fresh "E" in let E3 := fresh "E" in
    lazymatch type of E with clz128_mirror ?hi ?lo = _ =>
      destruct (nd_pure_lt64 hi lo clz ltac:(zrange) ltac:(zrange) ltac:(assumption) E K2) as (E1 & E2 & E3) end;
    match goal with O : rw_cells _ _ p _ |- _ => rewrite <- E1, <- E2, <- E3 in O end;
    finish ].


