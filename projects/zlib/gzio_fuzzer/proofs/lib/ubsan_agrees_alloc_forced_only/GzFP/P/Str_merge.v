(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/ClsW/Common/STRW_merge.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import StrFun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Str_merge () := KReplay.lz_vm "##QYC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4GzFP1P9Str_merge?le1_lit_of_mod8C56Stdlib6ZArith6BinInt1Z6shiftrC45stdpp9bitvector;definitions;bv_unsignedK47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude4sext!u3A:bv_extract!u2@1!t@;?!s<26BvBase@le_bytes_to_wor!v8-4Init9Datatypes4list02I!tu@2bv00!siB1!u7>Z02C!sd15Logic8eq_ind_rI!sb?0!y7<3add!zd{2v4!tF=mul!sC=sub!sC=pow!sC=divI!vF72eq!u|>6modulo!v#o4Spec6StrFun:byte_range!tk83and!tl>2le!y0@1!s`>t!sB<7div_mod!ym83no!s`==mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!xP;1I!|p;:comparison!w0>7!sL%e!sG<>pow!uq$nonneg!#5AF1!xa84True!tX>:pow!t3&I4!sJ&9micr!v6$:ZM!s1';!s_%!zl$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK2!#56;3nat!sEC1!t5K4!sO67EnvRing3Pol!#6FA!unL5!sOK7!w<N2!sRN!{4=!#8~$!x\76VarMap1t!u^8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!v[C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!yn8!t|35!sJF4K!uHL1!z`>5PExpr!{TF3Op2!x38!sp2!|e=!v>%!t8J5!t8E7!t8<6option!yl8!vf37!t^I!vbF!v;F!uLF4!z=<8B!u&&!sH6!}j-CZ!sT$Checker_sou!zr?bool!#D8>!sF$1!t@A=!t@0!sR6!}b&4f!|M5!#9u$5False00!#>;76!#E&$!#DEz;mod64_small!u269SatDivModCZ_div!#;L%!#<`3!#=w=2K!#<a<1!uMo3Lib9LiaTuning9zify_done!{mF3!#>9;?!#Nr$!ur$pow2!wN{4lw_u".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation LW w := (sext 64 (bv_extract 0 32 (le_bytes_to_word w))).
Local Notation M64 := 18446744073709551616%Z.

Definition v4 (b0 b1 b2 b3 : byte) : Z :=
  bv_unsigned b0 + 256 * bv_unsigned b1 + 65536 * bv_unsigned b2 + 16777216 * bv_unsigned b3.

Local Ltac br b := pose proof (byte_range b).

Lemma lw_u b0 b1 b2 b3 :
  bv_unsigned (LW [b0;b1;b2;b3]) = v4 b0 b1 b2 b3 + (2^64 - 2^32) * (bv_unsigned b3 / 128).
Proof. rewrite lw_unsigned4. reflexivity. Qed.

Lemma lw_wrap32 b0 b1 b2 b3 : bv_wrap 32 (bv_unsigned (LW [b0;b1;b2;b3])) = v4 b0 b1 b2 b3.
Proof.
  rewrite lw_u, bv_wrap32_eq. br b0; br b1; br b2; br b3. unfold v4.
  Z.div_mod_to_equations. lia.
Qed.

Lemma lw_mod32 b0 b1 b2 b3 : (bv_unsigned (LW [b0;b1;b2;b3])) mod 2^32 = v4 b0 b1 b2 b3.
Proof. rewrite <- bv_wrap32_eq. apply lw_wrap32. Qed.

Lemma swrap32_small x : 0 <= x < 2^31 -> bv_swrap 32 x = x.
Proof. intros. rewrite bv_swrap32_eq. rewrite Z.mod_small; lia. Qed.
Lemma mod64_small x : 0 <= x < 2^64 -> x mod M64 = x.
Proof. intros. apply Z.mod_small. lia. Qed.
Lemma mod32_small x : 0 <= x < 2^32 -> x mod 2^32 = x.
Proof. intros. apply Z.mod_small. lia. Qed.

Lemma swrap32_mod32 x : (bv_swrap 32 x) mod 2^32 = x mod 2^32.
Proof. rewrite bv_swrap32_eq. Z.div_mod_to_equations. lia. Qed.

Lemma mod64_mod32 x : (x mod M64) mod 2^32 = x mod 2^32.
Proof. Z.div_mod_to_equations. lia. Qed.

Lemma lor_mod32 a b : (Z.lor a b) mod 2^32 = Z.lor (a mod 2^32) (b mod 2^32).
Proof. rewrite <- !Z.land_ones by lia. apply Z.land_lor_distr_l. Qed.

Lemma shl_mod32 x j : 0 <= j -> (Z.shiftl x j) mod 2^32 = ((x mod 2^32) * 2^j) mod 2^32.
Proof. intros. rewrite Z.shiftl_mul_pow2, <- Zmult_mod_idemp_l by lia. reflexivity. Qed.

Lemma le4_lit_of_mod32 z (bs : list byte) : length bs = 4%nat ->
  (z mod M64) mod 2^32 = le_val (map bv_unsigned bs) -> le4 (Z_to_bv 64 z) = bs.
Proof.
  intros Hl Hz. apply le4_of_mod32; [exact Hl|]. rewrite unsigned_lit_wrap. exact Hz.
Qed.
Lemma le1_lit_of_mod8 z (b : byte) :
  (z mod M64) mod 2^8 = bv_unsigned b -> le1 (Z_to_bv 64 z) = [b].
Proof. intros Hz. apply le1_of_mod8. rewrite unsigned_lit_wrap. exact Hz. Qed.

Section merge.
  Variables b0 b1 b2 b3 c0 c1 c2 c3 : byte.

  Lemma lo24 : (bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (LW [b0;b1;b2;b3]))) 24)) mod M64 mod 2^32 = bv_unsigned b3.
  Proof.
    rewrite lw_wrap32, Z.shiftr_div_pow2 by lia. br b0; br b1; br b2; br b3. unfold v4.
    replace (_ / 2^24) with (bv_unsigned b3) by (Z.div_mod_to_equations; lia).
    rewrite swrap32_small, mod64_small by lia. apply Z.mod_small. lia.
  Qed.
  Lemma lo16 : (bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (LW [b0;b1;b2;b3]))) 16)) mod M64 mod 2^32 = bv_unsigned b2 + 256 * bv_unsigned b3.
  Proof.
    rewrite lw_wrap32, Z.shiftr_div_pow2 by lia. br b0; br b1; br b2; br b3. unfold v4.
    replace (_ / 2^16) with (bv_unsigned b2 + 256 * bv_unsigned b3) by (Z.div_mod_to_equations; lia).
    rewrite swrap32_small, mod64_small by lia. apply Z.mod_small. lia.
  Qed.
  Lemma lo8 : (bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (LW [b0;b1;b2;b3]))) 8)) mod M64 mod 2^32 = bv_unsigned b1 + 256 * bv_unsigned b2 + 65536 * bv_unsigned b3.
  Proof.
    rewrite lw_wrap32, Z.shiftr_div_pow2 by lia. br b0; br b1; br b2; br b3. unfold v4.
    replace (_ / 2^8) with (bv_unsigned b1 + 256 * bv_unsigned b2 + 65536 * bv_unsigned b3) by (Z.div_mod_to_equations; lia).
    rewrite swrap32_small, mod64_small by lia. apply Z.mod_small. lia.
  Qed.

  Lemma hi8 : (v4 c0 c1 c2 c3 * 2^8) mod 2^32 = 256 * bv_unsigned c0 + 65536 * bv_unsigned c1 + 16777216 * bv_unsigned c2.
  Proof. br c0; br c1; br c2; br c3. unfold v4. Z.div_mod_to_equations. lia. Qed.
  Lemma hi16 : (v4 c0 c1 c2 c3 * 2^16) mod 2^32 = 65536 * bv_unsigned c0 + 16777216 * bv_unsigned c1.
  Proof. br c0; br c1; br c2; br c3. unfold v4. Z.div_mod_to_equations. lia. Qed.
  Lemma hi24 : (v4 c0 c1 c2 c3 * 2^24) mod 2^32 = 16777216 * bv_unsigned c0.
  Proof. br c0; br c1; br c2; br c3. unfold v4. Z.div_mod_to_equations. lia. Qed.

  Lemma hi_a j : 0 <= j -> ((bv_swrap 32 (Z.shiftl (bv_unsigned (LW [c0;c1;c2;c3])) j)) mod M64) mod 2^32 = (v4 c0 c1 c2 c3 * 2^j) mod 2^32.
  Proof. intros. rewrite mod64_mod32, swrap32_mod32, shl_mod32, lw_mod32 by lia. reflexivity. Qed.
  Lemma hi_r j : 0 <= j -> ((Z.shiftl (bv_unsigned (LW [c0;c1;c2;c3])) j) mod M64) mod 2^32 = (v4 c0 c1 c2 c3 * 2^j) mod 2^32.
  Proof. intros. rewrite mod64_mod32, shl_mod32, lw_mod32 by lia. reflexivity. Qed.

  Local Ltac merge_tac lo hi hik k :=
    apply le4_lit_of_mod32; [reflexivity|];
    rewrite mod64_mod32, lor_mod32, lo, hi, hik by lia; cbn [map le_val];
    br b0; br b1; br b2; br b3; br c0; br c1; br c2; br c3;
    first [ rewrite (lor_add' _ _ k); [ lia | lia | lia | Z.div_mod_to_equations; lia ]
          | rewrite (lor_add _ _ k); [ lia | lia | lia | Z.div_mod_to_equations; lia ] ].

  Lemma merge_a24 :
    le4 (Z_to_bv 64 (Z.lor ((bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (LW [b0;b1;b2;b3]))) 24)) mod M64)
                            ((bv_swrap 32 (Z.shiftl (bv_unsigned (LW [c0;c1;c2;c3])) 8)) mod M64)))
    = [b3; c0; c1; c2].
  Proof. merge_tac lo24 hi_a hi8 8%Z. Qed.
  Lemma merge_a16 :
    le4 (Z_to_bv 64 (Z.lor ((bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (LW [b0;b1;b2;b3]))) 16)) mod M64)
                            ((bv_swrap 32 (Z.shiftl (bv_unsigned (LW [c0;c1;c2;c3])) 16)) mod M64)))
    = [b2; b3; c0; c1].
  Proof. merge_tac lo16 hi_a hi16 16%Z. Qed.
  Lemma merge_a8 :
    le4 (Z_to_bv 64 (Z.lor ((bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (LW [b0;b1;b2;b3]))) 8)) mod M64)
                            ((bv_swrap 32 (Z.shiftl (bv_unsigned (LW [c0;c1;c2;c3])) 24)) mod M64)))
    = [b1; b2; b3; c0].
  Proof. merge_tac lo8 hi_a hi24 24%Z. Qed.

  Lemma merge_r24 :
    le4 (Z_to_bv 64 (Z.lor ((Z.shiftl (bv_unsigned (LW [c0;c1;c2;c3])) 8) mod M64)
                            ((bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (LW [b0;b1;b2;b3]))) 24)) mod M64)))
    = [b3; c0; c1; c2].
  Proof. merge_tac lo24 hi_r hi8 8%Z. Qed.
  Lemma merge_r16 :
    le4 (Z_to_bv 64 (Z.lor ((Z.shiftl (bv_unsigned (LW [c0;c1;c2;c3])) 16) mod M64)
                            ((bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (LW [b0;b1;b2;b3]))) 16)) mod M64)))
    = [b2; b3; c0; c1].
  Proof. merge_tac lo16 hi_r hi16 16%Z. Qed.
  Lemma merge_r8 :
    le4 (Z_to_bv 64 (Z.lor ((Z.shiftl (bv_unsigned (LW [c0;c1;c2;c3])) 24) mod M64)
                            ((bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (LW [b0;b1;b2;b3]))) 8)) mod M64)))
    = [b1; b2; b3; c0].
  Proof. merge_tac lo8 hi_r hi24 24%Z. Qed.

  Lemma lwb0 : le1 (LW [b0;b1;b2;b3]) = [b0].
  Proof.
    apply le1_of_mod8. rewrite lw_u. br b0; br b1; br b2; br b3. unfold v4.
    Z.div_mod_to_equations. lia.
  Qed.
  Lemma lwb1 : le1 (Z_to_bv 64 (Z.shiftr (bv_unsigned (LW [b0;b1;b2;b3])) 8)) = [b1].
  Proof.
    ltac2:(KReplay.run1z (kr_t_Str_merge ()) [] "#$J$p%1p%2p%3p%4p'2g0000g001XS10g0028S11g002bS12g003@S13Q!s%1g003eS14O1O1S15O1S16!s2%7O1S18O1S19g004JQ12Q!s;%:Q!s9$55!s-&^Q1:g006<g007<S1;g007\!sV$6O1S1<O1S1=p,2b0Q1;Q!s1%1!s1,2!s1,3g008?S1>Q1=O1O3!s$&1O4O3O2S1?g008_S1@!t%&AO2!ss$g009=S1Bg009[S1Cg00:9S1Dg00:V!tH$!sM$!t<$!t6$O4g00<1S1Eg00<NS1Fg00<kS1GQ1@!v9$!v1&H!s6$!u~$IO2S1JQ1GQ!s<&!v+$KO2S1LO2S1Mg00=HS1NQ11Q1<!t6%2S1O!sy'!sl$PO1S1QO2S1RO2S1SO2S1TQ!u%$=eS1U!s1%>?S1VQ1VQ10f0Q1AO2!sk'!s%~!s%p!u^$WO1!s$1S1X!s95Y!s93!s$eS1ZO2!wq'AO2S1[O2!w^,1O2S1\O3i201zpB0120Q1BQ1CQ1NQ1TQ1[O2S1]!s7$U!s+$VQ1Vf0Q!s}%!sr$\O3!s`%S1^g00>_S1_!z%$O1g00@BS1`g00@]S1ag00A9S1b!tO,0O2S1cO2g00AWS1dQ1c!xO$WO1S1eO2O2Q!st%1O1Q1`Q1aQ1bQ1\O2Q1dQ1\Q!sK02!sK0!t2'2O2S1f!sX&f!sX13!sX0OO2S1g!sN$O!sN&g00B3S1h!s8$!zm$ig00BTS1j!v1'QQ1bO3S1kO1!s9'OQ1DQ1E!sB$RO2!vU$!sf'lO2O3pB1000S1mg00BmS1n!sF,o!tN$b!s4&p!tm-l!u:&l!sB&qO2S1r!sq'sg00CTS1t!sq,u!sU$!tn$2!sn$!s4%!sn$a!sn$bO2O2!sh'vg00D;S1w!sh,xQ1k!uK'R!u^$!sS'yg00DaS1z!sS,{!sS-lQ1O!sS,|!sd$!s=%CQ1h!v=$!s%+c!vI$e!xE$O2!s3$@Q1XO1S1}Q1f!s;/YO1S1~!wp$O2S20!s>$Mf1!sJ%!zN$!w^+[!w^%21O1S22!s<'DQ!s\+2!sk%3!ws'[Q1NQ23!sn$!w{%!s3+!uA'Q1n!s;'!wm'[O2S24!wm-V!t303!t3%5!sO&6!s_%26!t#&!s}'tQ!sI&!s}$!u1$2S27!w|'[!s}34!s}%8!s}&9!xA%29!xA0Q1wQ!sI&Q2!z[+N!so05O2S2:O2S2;!tN&!xS+Q1zQ!s<'!se,!tV16!tV%<!sL&<!sb,NQ!s<'!s\57!wv-Cf5g00EGS2=g00EaS2>g00FGS2?!v~'O2Q24eO1S2@!w-+f0!vJ$f0!sH&S2Af=Q2=Q2>Q!s`&Q!t4%p!s`$B!s`,8O2S2CQ1df8!sK&S2Dg00FhS2E!#:s&!#7g%g00GPS2FQ2F!#;R&2G!#6Z%2HO1S2IO2S2J!x|'HO2S2K!xy&2I!y=,GQ1H!s7$S2L!}%+2M!s/'N!yT'!sg$Og00H5S2Pg00HQS2Q!sc%f1O3pB0000i212HapB0121S2RQ2OQ2P!tD'LO2S2S!t$%pB1!sI$TQ!uQ&AO2S2UQ!tr+!s7%VQ24!tY'W!s/'X!s}&!tM%1A!tM,!tG'Y!tG01[!uO'!tD'Z!tD'KO2!tA-K!v5,!v&-[!yP&!tC0K!tC3!t@1L!t@1!t='!w,$\!t@-!wO-J!t@,]!s/'^!tC1I!u`5_!tF1JO2S2`!uc1aQ!yT4!yL/b!s,%cO1S2dO2S2e!tn,2d!y?3!sH$f!ty,g!s/'h!ty02d!ty5i!x|1fO2S2j!ty1kf1!|91H!|s%KeS2lO1S2mQ2gf4Q!s3%nQ2]f7!s3&oQ2[f:!s3$Q2Wf=!s0&M!~D$!s%8;g00I5S2pg00IaS2qg00JMS2r!#Ci$K6S2s!s1&_S2tQ!s%1g00L>S2u!v\%vO1S2wO1S2xO1S2yO1S2zO2S2{Q!sv'L]S2|!s1%MFS2}!s1&gS2~!wR%2S30Q!tA$Q2xO2S31O3S32!sg+NES33!s1&nS34!u;$~O2!sZ'wO2S35O3!s6'tQ!tl$2S36!#Hv$g00OWS37!sx%!sM'uO2S38!s:'|!s+$}!s+$~Q1X!sg%9Q!t[%:Q!sr%g00PCS3;!#4w$;Q2pQ!s}3yO2S3<!s:&31!sC1vO2S3=Q!uE$Q!u@&eO2S3>Q38O3S3?!u$%Q3;O2Q1>Q2p!#K5$g00PoS3@!s7$g00QOS3A!sk$!s+,g00QmS3BQ1Cf8O2f4g00RKS3CQ1CO1O4f2Q!sC%6O2S3DO4f1!se'!s=$5O2S3Ef3!s5&7O2S3FO4O!sn$iS3G!sn$g00SGS3Hg00SkS3I!s;'TVS3Jg00U5S3KQ3Kg00UUS3Lg00V5S3MQ!sQ&Q3JQ!sG$Q!sB%YS3N!sB:W=S3O!uO%WhS3P!vM$bO2S3Qg00XKS3Rg00Y2S3S!sA$!uN$T!t~$YUS3UO7Q!t&9Q!s}$Q3Tg00Z5S3Vg00Z\S3W!s<$!t6%HO2S3XQ1<O3S3YO4Q3UO7O7g00[?S3ZQ3KO1Q3H!t,9H!uH:[aS3[!sY9!tw@Yg00\ES3\Q3Q!tY'6S3]Q!tW+!se>g00\lS3^!sp$!s+5!vZ$2!vu$_g00]OS3`!u~-!z]$a!sM&14O2S3b!za%!sL/}O2S3c!sL'3!~7+d!sQ5~O2!tC'F!sN+e!sN,g00^2S3f!sY$!wX%XQ19O3S3g!s7-:!sX%!t?%!zy$h!s8%\!uO'!tC%Y!t;-!#SE&O2S3iO3Q3TO3!vm'8Q!xCXQ!x>X!v$%QO2S3jQ!xD3k!xDHQ3e!ub4jQ3hO3S3l!uj'GO2S3m!u[OM!uDVQQ3RQ3_!t3&S3n!sVB_Q3VQ3a!|b+!ufJ!zy5b!uo'aQ!z$1cQ!yh/Q!yc32Q2HO1O3!s91c!#6i$S3o!ve$O3S3p!w%$i!v]+!s$%g00^U!tx,LO2S3qg00_7f0f2Q2=g00_iS3rg00`IS3sO2Q1UQ!s6%if0f2O2Q3sO3dg00a!#I<$bf1O3O4S3ti224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x!#Uf$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<Q1!#?>:!#IE&7O2S3uQ1df7!#JL'1g00b4S3v!#Am%3w!#Of+!s%'f7!#Q-$!#On$!s2$}!#Nm$!s2$~!#Mz$Q2:O2!#P0'f6O2f9!#Ov-kQ!t3,x!t3%f5!#UU'!sV5`Q!#KA'!#W/%!tf0f4!tc&5!tc-6!s2+FQ2L!#CY$3y!uo%zO2f8!t,'!s+8125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0fBfIQ1cfCfJQ1OQ1fQ1\fAfHfOfSO<i2=7__arith!x~$=i2>7__sat22!s7$>i2?!s7&0!s7$?i2@!s7%18!s7$@i2A!s7&6!s7$Ai2B!s7&4!s7$Bi2C!s7&3!s7$C!s='D!s=&5!s7$D!se'E!s=&7!s7$E!t5'F!s=&9!s7$F!t]'G!tn&1!s7$G!u,'H2H!tM%Hi2I2H!s[%Ii2J2r!u@%Ji2K2q!s2%Ki2L3H1!uj%Li2M3H1!sv%Mi2N3H1!sM%N!sk'O2H!ut%Oi2P1r!s1$Pi2Q1q!s1$Qi2R2H!u5%Ri2S2H!v9%Si2T2H!ud%T!tk'U2H!v5%U!{;4\!yT%!#Y+-}!#X|&3{Q1EQ3yQ1R!s6%|!#Ub,SO!#T>$S3}O3g00bQQ1CQ3|Q1^!#aH%3|!t9$!#U[%!#S~%!#a5,Q1iQ1mQ1oQ1sQ1uQ1vQ1xQ1yQ1{Q!#[G7!t^'!#Z\-!#ZF-!sF+!#ZF$3~Q!#ZF-3~!~K'1V!s3,!#ZF-!s;&Q!#Z;4!t$+!#Z;$4!uB%S41!#ND$41!st&!sr'tQ!sI&Q!#Z04!sr+!#Z0$4!ve&43O2Q1aQ43!#Z03!sI&!#Z02!so+!~X$S44!w#&!#Z,/!s<'!#Z,1!sb+6O2S45O2S4!#\O$Q46!#Z0-!s<'!s_/3z!wC'1CQ2@Q2AQ2BQ2DQ2UQ2XQ2YQ2ZQ2JQ2NQ2RQ2TQ2eQ2hQ2iQ2kQ2mQ2gQ2nQ2MQ2oQ2WQ1!#Oj8Q2pQ2q!#Km3!yj$39Q35O3Q38!#<2$!#LP&3?!#L<0tQ2zO1S47O2S4!#M`030Q3<O3!s_'!#L^-}O2S4!#Mo$Q3=!#L^$!#L`%O2!th42!si04!thD!#Q-%Q!#NA+:!sY$!t42!#Mp+Q!#Mk%Q!#Mf3Q3Ff3Q!#MU/E!#MK34O2S4:f7Q3DO4O4Q!#M<%!#B>ub!#B>&4;!sVBbQ3VQ!#Kz,!#FXZ]!#Bw[d!#Bw,h!#Bw1i!s6/oQ3_!#I,:TO3Q3b!#Hpe!#GwJi!#Gw6_O3Q!#Gi~!#Gi-d!t3&!sSBd!#Gf1S4<!uXJb!uX$d!#FN1Q3qQ3!#D}$!#<-$!#:l$!#DW$!#DO$!#DG$!#D?$!#D7$9!#DY$!#DQ$Q!#3l72AQ!#Cn3f3!#B-%4!#B-,!#B:$45O!#C_,8O2f!#97-!#CS'6!sJ'Qf7O2f8!#CS0!#EY$!}L$=Q1df4!#C]/f4f5!#Bzff0f=fCfD!#Bo+<f;fBfIfMO;!v[$=!s+$@!s+$A!s+$B!s+$C!s2-D!sD-E!sV-H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!sJ-O!s+$P!s+$Q!s+$R!s+$S!s+$T!sz-UQ1VQ3|Q1ZO2g00bmQ3|g00dQ!#s;&Q1g!#=0&QO2S4>!s4'R!#fW,000!#9w0\Q2^Q2_Q2a!#:'/!#?g%!#vJ%!#cg$g00eBO!#lt$3Q1rg00ehg00!vj&!tC$?eQ4?f0Q2PQ2Of5f0f1O2i2V1!#k#$VQ2OQ2j!wP$Vf6!#cw%gf3!sW&:!sW%!sR-`!sR&;!sR&]f6!sR&?!sR4S!sR&@!#dw&p-0Q!#<,7!#9t+!#:}-!$%DW!#o6$!s%uGO1!s$[S4@!sIEAO1S4BO1!#ec+tQ2tQ47O1S4CO1O2S4D!#>E'!#e;1!s_04CO2S4E!#>q8@!voW!u6E!s$$2!#@75>!#?L$!s:&6!#?U%!#?%,!#@52!#An'!u8/=!#@548!t63!v<-!uh24A!tk$!v15>Q48O3!u+$!#@cP4:!#@Q,BQ1Cf3O2!#@A\ng00gh!sB7f7O6!#?\\!#^=Vl!#?,$!#>gb!#=9Ee!#Bd'F!t4D!suFj!#>0'!ujH!s[%h!#=V,!#?tY4F!v|E!#`29!t69!#?i-!tXQ!#FLH!tX7!#BG\p!#BGHp!tI$g!tI+!#Ag&!#Ak\i2W4__p!#`<$W!#9Q6`Q4=f5O2!#A#+4!#A#+5O2f6!#A#,4=Q4>Q3u!#=1/!#A<'5O2Q1df5!#A9%S4GQ!s%%!#T,+!#Bt&6!#Bt%7!#Bt,8!s2'3yf9!sg%H!sx$Q4HQ1J!#SK+!s+D!#B4BWf0Q1qQ1lQ1R!#B1+;f<fCfEfFfGO<!v{$=i2X6__sat!#[S$Xi2Y!s6%!#Zj$Yi2Z2z!#^G$Zi2[!sB%!#Zd$[i2\!s6%!#Zh$\!sL']!s<%!#Zr$]i2^!s6%!#\i$^!sL%!vP,3|!uy%3|!uy&e!#BC4!s`-]!t:-[!tr%!s+$Xi2_!#^K%!#]/$_O2O6Q3}f0O!tn%U!#VO,VQ1]!$=91ei2`2H!z8%`i2a2H!#^+$ai2b2H!sz%bi2c1!tb%cQ10Q1TQ1AO2g00hL!s3%!#9&&!#8~+!#RL$!#8b+!|[F!#o3$A!#9B$!|c$!|$9Q2Vf!tg%=O3O6Q1?g00i5!$FE8O6O3o").
Qed.
  Lemma lwb2 : le1 (Z_to_bv 64 (Z.shiftr (bv_unsigned (LW [b0;b1;b2;b3])) 16)) = [b2].
  Proof.
    apply le1_lit_of_mod8. rewrite lw_u, Z.shiftr_div_pow2 by lia. br b0; br b1; br b2; br b3. unfold v4.
    replace (_ / 2^16) with (bv_unsigned b2 + 256 * bv_unsigned b3 + (2^48 - 2^16) * (bv_unsigned b3 / 128))
      by (Z.div_mod_to_equations; lia).
    rewrite mod64_small by lia. Z.div_mod_to_equations. lia.
  Qed.
End merge.
