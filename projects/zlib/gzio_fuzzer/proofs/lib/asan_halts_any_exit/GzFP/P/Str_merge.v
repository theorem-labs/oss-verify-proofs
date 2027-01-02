(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/ClsW/Common/STRW_merge.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Spec Require Import StrFun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Str_merge () := KReplay.lz_vm "##PoC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit4GzFP1P9Str_merge?le1_lit_of_mod8C56Stdlib6ZArith6BinInt1Z6shiftrC45stdpp9bitvector;definitions;bv_unsignedK47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude4sext!u3A:bv_extract!u2@1!t@;?!s<26BvBase@le_bytes_to_wor!v8-4Init9Datatypes4list02I!tu@2bv00!siB1!u7>Z02C!sd15Logic8eq_ind_rI!sb?0!y7<3add!zYp2v4!t;=mul!sC=sub!sC=pow!sC=divI!v;72eq!uq>6modulo!utd4Spec6StrFun:byte_range!t`83and!ta>2le!xr@1!s`>t!sB<7div_mod!yW83no!s`==mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!xE;1I!|Z;:comparison!w0>7!sL%e!sG<>pow!uq$nonneg!#5'F1!xa84True!tX>:pow!t3&I4!sJ&9micr!v6$:ZM!s1';!s_%!za$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK2!#4x;3nat!sEC1!t5K4!sO67EnvRing3Pol!#60A!unL5!sOK7!w<N2!sRN!{4=!#8h$!x\76VarMap1t!u^8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!v[C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!yn8!t|35!sJF4K!uHL1!z`>5PExpr!{TF3Op2!x38!sp2!|e=!v>%!t8J5!t8E7!t8<6option!yl8!vf37!t^I!vbF!v;F!uLF4!z=<8B!u&&!sH6!}j-CZ!sT$Checker_sou!zr?bool!#Cz>!sF$1!t@A=!t@0!sR6!}b&4f!|M5!#9u$5False00!#>;76!#Dl$!#D/o;mod64_small!u#69SatDivModCZ_div!#;A%!#<U3!#=l=2K!#<V<1!uBd3Lib9LiaTuning9zify_done!{WF3!#={;?!#NF$!ug$pow2!w8p4lw_u".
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
    ltac2:(KReplay.run1z (kr_t_Str_merge ()) [] "#$J$p%1p%2p%3p%4p'2g0000g001MS1!s-$mS11g002WS12g0035S13Q!s%1g003ZS14O1O1S15O1S16!s2%7O1S18O1S19g004?Q12Q!s;%:Q!s9%j!s-%5SQ1:g0061g0071S1;g007Q!sV$6O1S1<O1S1=p,2b0Q1;Q!s1%1!s1,2!s1,3g0084S1>Q1=O1O3!s$&1O4O3O2S1?g008TS1@!t%&AO2!ss$g0092S1Bg009PS1Cg009nS1Dg00:K!tH$!sM$!t<$!t6$O4g00;[S1Eg00<8S1Fg00<US1GQ1@!v9$!v1&H!s6$!u~$IO2S1JQ1GQ!s<&!v+$KO2S1LO2S1Mg00=2S1NQ11Q1<!t6%2S1O!sy'!sl$PO1S1QO2S1RO2S1SO2S1TQ!u%$=OS1U!s1&iS1VQ1VQ10f0Q1AO2!sk'!s%~!s%p!u^$WO1!s$1S1X!s95Y!s93!s$eS1ZO2!wq'AO2S1[O2!w^,1O2S1\O3i201zpB0120Q1BQ1CQ1NQ1TQ1[O2S1]!s7$U!s+$VQ1Vf0Q!s}%!sr$\O3!s`%S1^g00>IS1_!z%$O1g00?aS1`g00@<S1ag00@XS1b!tO,0O2S1cO2g00A6S1dQ1c!xO$WO1S1eO2O2Q!st%1O1Q1`Q1aQ1bQ1\O2Q1dQ1\Q!sK02!sK0!t2'2O2S1f!sX&f!sX13!sX0OO2S1g!sN$O!sN&g00ARS1h!s8$!zm$ig00B3S1j!v1'QQ1bO3S1kO1!s9'OQ1DQ1E!sB$RO2!vU$!sf'lO2O3pB1000S1mg00BLS1n!sF,o!tN$b!s4&p!tm-l!u:&l!sB&qO2S1r!sq'sg00C3S1t!sq,u!sU$!tn$2!sn$!s4%!sn$a!sn$bO2O2!sh'vg00CZS1w!sh,xQ1k!uK'R!u^$!sS'yg00D@S1z!sS,{!sS-lQ1O!sS,|!sd$!s=%CQ1h!v=$!s%+c!vI$e!xE$O2!s3$@Q1XO1S1}Q1f!s;/YO1S1~!wp$O2S20!s>$Mf1!sJ%!zN$!w^+[!w^%21O1S22!s<'DQ!s\+2!sk%3!ws'[Q1NQ23!sn$!w{%!s3+!uA'Q1n!s;'!wm'[O2S24!wm-V!t303!t3%5!sO&6!s_%26!t#&!s}'tQ!sI&!s}$!u1$2S27!w|'[!s}34!s}%8!s}&9!xA%29!xA0Q1wQ!sI&Q2!z[+N!so05O2S2:O2S2;!tN&!xS+Q1zQ!s<'!se,!tV16!tV%<!sL&<!sb,NQ!s<'!s\57!wv-Cf5g00DfS2=g00E@S2>g00EfS2?!v~'O2Q24eO1S2@!w-+f0!vJ$f0!sH&S2Af=Q2=Q2>Q!s`&Q!t4%p!s`$B!s`,8O2S2CQ1df8!sK&S2Dg00FGS2E!#:s&!#7g%g00FoS2FQ2F!#;R&2G!#6Z%2HO1S2IO2S2J!x|'HO2S2K!xy&2I!y=,GQ1H!s7$S2L!}%+2M!s/'N!yT'!sg$Og00GTS2Pg00H0S2Q!sc%f1O3pB0000i212HapB0121S2RQ2OQ2P!tD'LO2S2S!t$%pB1!sI$TQ!uQ&AO2S2UQ!tr+!s7%VQ24!tY'W!s/'X!s}&!tM%1A!tM,!tG'Y!tG01[!uO'!tD'Z!tD'KO2!tA-K!v5,!v&-[!yP&!tC0K!tC3!t@1L!t@1!t='!w,$\!t@-!wO-J!t@,]!s/'^!tC1I!u`5_!tF1JO2S2`!uc1aQ!yT4!yL/b!s,%cO1S2dO2S2e!tn,2d!y?3!sH$f!ty,g!s/'h!ty02d!ty5i!x|1fO2S2j!ty1kf1!|91H!|s%KeS2lO1S2mQ2gf4Q!s3%nQ2]f7!s3&oQ2[f:!s3$Q2Wf=!s0&M!~D$!s%8;g00HTS2pg00I@S2qg00IlS2r!#Ci$JUS2s!s1%K>S2tQ!s%1g00K]S2u!v\%vO1S2wO1S2xO1S2yO1S2zO2S2{Q!sv'L<S2|!s1&eS2}!s1%MFS2~!wR%2S30Q!tA$Q2xO2S31O3S32!sg+MdS33!s1%NMS34!u;$~O2!sZ'wO2S35O3!s6'tQ!tl$2S36!#Hv$g00O6S37!sx%!sM'uO2S38!s:'|!s+$}!s+$~Q1X!sg%9Q!t[%:Q!sr%g00ObS3;!#4w$;Q2pQ!s}3yO2S3<!s:&31!sC1vO2S3=Q!uE$Q!u@&eO2S3>Q38O3S3?!u$%Q3;O2Q1>Q2p!#K5$g00PNS3@!s7$g00PnS3A!sk$!s+,g00QLS3BQ1Cf8O2f4g00QjS3CQ1CO1O4f2Q!sC%6O2S3DO4f1!se'!s=$5O2S3Ef3!s5&7O2S3FO4O4g00RHS3G!sn$g00RfS3Hg00SJS3I!s;'T5S3Jg00TTS3KQ3Kg00U4S3Lg00UTS3MQ!sQ&Q3JQ!sG$Q!sB$V8S3N!sB;\S3O!uO%WGS3P!vM$bO2S3Qg00WjS3Rg00XQS3S!sA$!uN$T!t~$Y4S3UO7Q!t&9Q!s}$Q3Tg00YTS3Vg00Z;S3W!s<$!t6%HO2S3XQ1<O3S3YO4Q3UO7O7g00Z^S3ZQ3KO1Q3H!t,9H!uH:[@S3[!sY9!tw@Yg00[dS3\Q3Q!tY'6S3]Q!tW+!se>g00\KS3^!sp$!s+5!vZ$2!vu$_g00\nS3`!u~-!z]$a!sM&14O2S3b!za%!sL/}O2S3c!sL'3!~7+d!sQ5~O2!tC'F!sN+e!sN,g00]QS3f!sY$!wX%XQ19O3S3g!s7-:!sX%!t?%!zy$h!s8%\!uO'!tC%Y!t;-!#SE&O2S3iO3Q3TO3!vm'8Q!xCXQ!x>X!v$%QO2S3jQ!xD3k!xDHQ3e!ub4jQ3hO3S3l!uj'GO2S3m!u[OM!uDVQQ3RQ3_!t3&S3n!sVB_Q3VQ3a!|b+!ufJ!zy5b!uo'aQ!z$1cQ!yh/Q!yc32Q2HO1O3!s91c!#6i$S3o!ve$O3S3p!w%$i!v]+!s$%g00^4!tx,LO2S3qg00^Vf0f2Q2=g00_HS3rg00_hS3sO2Q1UQ!s6$`Hf0f2O2Q3sO3dg00a!#8T$bf1O3O4S3ti224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x!#Uf$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<Q1!#?>:!#IE&7O2S3uQ1df7!#JL'1g00aSS3v!#Am%3w!#Of+!s%'f7!#Q-$!#On$!s2$}!#Nm$!s2$~!#Mz$Q2:O2!#P0'f6O2f9!#Ov-kQ!t3,x!t3%f5!#UU'!sV5`Q!#KA'!#W/%!tf0f4!tc&5!tc-6!s2+FQ2L!#CY$3y!uo%zO2f8!t,'!s+8125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0fBfIQ1cfCfJQ1OQ1fQ1\fAfHfOfSO<i2=7__arith!x~$=i2>7__sat22!s7$>i2?!s7&0!s7$?i2@!s7%18!s7$@i2A!s7&6!s7$Ai2B!s7&4!s7$Bi2C!s7&3!s7$C!s='D!s=&5!s7$D!se'E!s=&7!s7$E!t5'F!s=&9!s7$F!t]'G!tn&1!s7$G!u,'H2H!tM%Hi2I2H!s[%Ii2J2r!u@%Ji2K2q!s2%Ki2L3H1!uj%Li2M3H1!sv%Mi2N3H1!sM%N!sk'O2H!ut%Oi2P1r!s1$Pi2Q1q!s1$Qi2R2H!u5%Ri2S2H!v9%Si2T2H!ud%T!tk'U2H!v5%U!{;4\!yT%!#Y+-}!#X|&3{Q1EQ3yQ1R!s6%|!#Ub,SO!#T>$S3}O3g00b0Q1CQ3|Q1^!#aH%3|!t9$!#U[%!#S~%!#a5,Q1iQ1mQ1oQ1sQ1uQ1vQ1xQ1yQ1{Q!#[G7!t^'!#Z\-!#ZF-!sF+!#ZF$3~Q!#ZF-3~!~K'1V!s3,!#ZF-!s;&Q!#Z;4!t$+!#Z;$4!uB%S41!#ND$41!st&!sr'tQ!sI&Q!#Z04!sr+!#Z0$4!ve&43O2Q1aQ43!#Z03!sI&!#Z02!so+!~X$S44!w#&!#Z,/!s<'!#Z,1!sb+6O2S45O2S4!#\O$Q46!#Z0-!s<'!s_/3z!wC'1CQ2@Q2AQ2BQ2DQ2UQ2XQ2YQ2ZQ2JQ2NQ2RQ2TQ2eQ2hQ2iQ2kQ2mQ2gQ2nQ2MQ2oQ2WQ1!#Oj8Q2pQ2q!#Km3!yj$39Q35O3Q38!#<2$!#LP&3?!#L<0tQ2zO1S47O2S4!#M`030Q3<O3!s_'!#L^-}O2S4!#Mo$Q3=!#L^$!#L`%O2!th42!si04!thD!#Q-%Q!#NA+:!sY$!t42!#Mp+Q!#Mk%Q!#Mf3Q3Ff3Q!#MU/E!#MK34O2S4:f7Q3DO4O4Q!#M<%!#B>ub!#B>&4;!sVBbQ3VQ!#Kz,!#FXZ]!#Bw[d!#Bw,h!#Bw1i!s6/oQ3_!#I,:TO3Q3b!#Hpe!#GwJi!#Gw6_O3Q!#Gi~!#Gi-d!t3&!sSBd!#Gf1S4<!uXJb!uX$d!#FN1Q3qQ3!#D}$!#<-$!#:l$!#DW$!#DO$!#DG$!#D?$!#D7$9!#DY$!#DQ$Q!#3l72AQ!#Cn3f3!#B-%4!#B-,!#B:$45O!#C_,8O2f!#97-!#CS'6!sJ'Qf7O2f8!#CS0!#EY$!}L$=Q1df4!#C]/f4f5!#Bzff0f=fCfD!#Bo+<f;fBfIfMO;!v[$=!s+$@!s+$A!s+$B!s+$C!s2-D!sD-E!sV-H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!sJ-O!s+$P!s+$Q!s+$R!s+$S!s+$T!sz-UQ1VQ3|Q1ZO2g00bLQ3|g00ce!#s;&Q1g!#=0&QO2S4>!s4'R!#fW,000!#9w0\Q2^Q2_Q2a!#:'/!#?g%!#vJ%!#cg$g00dVO!#lt$3Q1rg00e<g00eX!#tf'4?eQ4?f0Q2PQ2Of5f0f1O2i2V1!#k#$VQ2OQ2j!wP$Vf6!#cw%gf3!sW&:!sW%!sR-`!sR&;!sR&]f6!sR&?!sR4S!sR&@!#dw&p-0Q!#<,7!#9t+!#:}-!$%DW!#o6$!s%uGO1!s$[S4@!sIEAO1S4BO1!#ec+tQ2tQ47O1S4CO1O2S4D!#>E'!#e;1!s_04CO2S4E!#>q8@!voW!u6E!s$$2!#@75>!#?L$!s:&6!#?U%!#?%,!#@52!#An'!u8/=!#@548!t63!v<-!uh24A!tk$!v15>Q48O3!u+$!#@cP4:!#@Q,BQ1Cf3O2!#@A\ng00g1!sB7f7O6!#?\\!#^=Vl!#?,$!#>gb!#=9Ee!#Bd'F!t4D!suFj!#>0'!ujH!s[%h!#=V,!#?tY4F!v|E!#`29!t69!#?i-!tXQ!#FLH!tX7!#BG\p!#BGHp!tI$g!tI+!#Ag&!#Ak\i2W4__p!#`<$W!#9Q6`Q4=f5O2!#A#+4!#A#+5O2f6!#A#,4=Q4>Q3u!#=1/!#A<'5O2Q1df5!#A9%S4GQ!s%%!#T,+!#Bt&6!#Bt%7!#Bt,8!s2'3yf9!sg%H!sx$Q4HQ1J!#SK+!s+D!#B4BWf0Q1qQ1lQ1R!#B1+;f<fCfEfFfGO<!v{$=i2X6__sat!#[S$Xi2Y!s6%!#Zj$Yi2Z2z!#^G$Zi2[!sB%!#Zd$[i2\!s6%!#Zh$\!sL']!s<%!#Zr$]i2^!s6%!#\i$^!sL%!vP,3|!uy%3|!uy&e!#BC4!s`-]!t:-[!tr%!s+$Xi2_!#^K%!#]/$_O2O6Q3}f0O!tn%U!#VO,VQ1]!$=91ei2`2H!z8%`i2a2H!#^+$ai2b2H!sz%bi2c1!tb%cQ10Q1TQ1AO2g00gU!s3%!#9&&!#8~+!#RL$!#8b+!|[F!#o3$A!#9B$!|c$!|$9Q2Vf!tg%=O3O6Q1?g00h>!$FE8O6O3o").
Qed.
  Lemma lwb2 : le1 (Z_to_bv 64 (Z.shiftr (bv_unsigned (LW [b0;b1;b2;b3])) 16)) = [b2].
  Proof.
    ltac2:(KReplay.run1z (kr_t_Str_merge ()) [] "#$EYp%1p%2p%3p%4p'2g0000g001MS1!s-$mS11g002WS12g0035S13Q!s%1g003ZS14O1O1S15O1S16O1S17O1S18O1S19O1S1:g004?Q12Q!s;%;Q!s9%j!s-%5SQ1;g0061g0071S1<g007Q!sV$!su$=O1S1>p,2b0Q1<Q!s1%1!s1,2!s1,3g0084S1?Q1>O1O3!s$&1O4O3O2S1@g008TS1AQ!ts%BO2!sh$g0092S1Cg009PS1Dg009nS1Eg00:K!tH$!tB$!sR$!t6$O4g00;[S1Fg00<8S1Gg00<US1HQ1A!v<$!v4&I!s6$!u~$JO2S1KQ1HQ!s<&!v+$LO2S1MO2S1Ng00=2S1OQ11Q1=!t6%2S1P!sy'!sl$QO1S1RO2S1SO2S1TO2S1UQ!u%$=OS1V!s1&iS1WQ1WQ10f0Q1BO2!sk'!s%~!s%p!u^$XO1!s$1S1Y!s95Z!s93!s$eS1[O2!wq-!zG$\O2S1]O2!wf,2O2S1^O3i201zpB0120Q1CQ1DQ1OQ1U!sg'BO2S1_O2S1`!sB$V!s+$WQ1Wf0Q!t8%!s}$^O3!sk%S1ag00>IS1b!z<$O1g00?aS1cg00@<S1dg00@XS1e!tZ,0O2S1fO2g00A6S1gQ1f!u1$XO1S1hO2O2Q!st%1O1Q1cQ1dQ!se/1O2S1iO2Q1gQ1iQ!sX02!sX0^!sK&^!sK13!sK0PO2S1j!sN$P!sN&g00ARS1k!s8$!{$$lg00B3S1m!v1'RQ1eO3S1nO1!s9'PQ1EQ1F!sB$SO2!vU$!sf'oO2O3pB1000S1pg00BLS1q!sF,r!tN$e!s4&s!tm-o!u:&o!sB$O2S1t!sn'ug00C3S1v!sn,w!sR$!tk$2!sk$!s4%!sk$d!sk$eO2O2!sh'xg00CZS1y!sh,zQ1n!uH'S!u[$!sS'{g00D@S1|!sS,}!sS-oQ1P!sS,~!sd$!s=%DQ1k!v:$!s%+f!vF$hQ1i!w]%F!xn$YO1S20!w}$!s;,ZO1S21!wm$O2S2!s>%Nf1!sJ%_O2Q!w[,_!w[%23!w[,EQ!sY+2!sh%4!wm'_Q1OQ24!sk$!wu%!s3+!u>'Q1q!s;'!wg'_O2S25!wg-W!t303!t3%6!sO&7!s_%27!t#&!s}'vQ!sI&!s}$_!wv0_!sz34O2S28O2S29!s}&:!x>%2:!x>0Q1yQ!sI&Q23!ux'O!sr05!tn%;!tK&!xM+Q1|Q!s<'!sb,!tV16!sb%<!sL&<!sb,OQ!s<'!s\57!wp-Df5g00DfS2=g00E@S2>g00EfS2?!v{'O2Q25e!}X-f0O2S2@Q1gf0!sH&f=Q2=Q2>Q!s]&!|#$Q1seO1S2A!s`,!vR$BQ1gf8!|L'2Cg00FGS2D!#6/&!#7q+g00FoS2E!#;Y&2F!#6a%2GO1S2HO2S2I!xv'IO2S2J!xs&2H!y7,HQ1I!s7$S2K!|x+2L!s/'M!yN'!sg$Ng00GTS2Og00H0S2P!sc%f1O3pB0000i212HapB0121S2QQ2NQ2O!tD'KO2S2R!t$%pB1!sI$SQ!uQ&LO2Q!to+!s4$!to&M!td,T!x/&!s|%!tL%1L!tL,!tF%!tC0!se,!t@%!t='BO2S2U!t@-!s7$VQ25!t;'W!s/'X!t>1B!t>3S2Y!tA1!{Z$Z!u^1[!tG'JO2S2\!tG-J!ua,!wG-]!s/'^!tL1J!tL5_!tL1!w+$`!tL1af1!zA1I!zx%JeS2bO1S2cQ2]f4Q!s3%dQ2Wf7!s3&eQ2Tf:!s3$Q2L!|?$!s%8<g00HTS2fg00O6S2gg00IlS2h!#An$JUS2i!s1%K>S2jQ!s%4g00K]S2k!{%%lO1S2mO1S2nO1S2oO1S2pO1S2qO2S2rQ!s~$Q!sy$Q2pO2S2sQ!t:'MdS2t!s1%NMS2u!tn$hO2S2v!sX'nO2S2wO3S2x!sq1lO2S2yQ!sf$Q!sa%20O2!sE'kO2S2z!#F~'3g00ObS2{O2Q1<Q!us$I@S2|!s{1jQ2qO1O2S2}!ts+L<S2~!s1&eS30!u1&FS31!~/%2S32Q2sO3!sr'!ta/1!ta,oO2S33O3!t;-k!se%4!tr%Q2g!si'z!s/'~Q1DQ!tC$Q31Q1YO!sw$!t;-w!t>'vQ!sn'O3Q2{!#4i$?Q2f!#I}$g00PNS35!s7$g00PnS36!s}$!s+,g00QLS37Q1Df8O2f4g00QjS38Q1DO1O4f2Q!sC%6O2S39O4f1!se'!s=$5O2S3:f3!s5&7O2O4O4g00RHS3;!sk$g00RfS3<g00SJS3=!s;'T5S3>g00TTS3?Q3?g00U4S3@g00UTS3AQ!sQ&Q3>Q!sG$Q!sB$V8S3B!sB;\S3C!uL%WGS3!{d%eO2S3Eg00WjS3Fg00XQS3G!sA$!uK$H!t~$Y4S3IO7Q!t&9Q!s}$Q3Hg00YTS3Jg00Z;S3K!s<$!t6%IO2S3LQ12Q17O1O3S3MO4Q3IO7O7g00Z^S3NQ3?O1Q3<!t29<!uM:[@S3O!sY9!t|@Mg00[dS3PQ3E!tY'6Q!tT+!sb>g00\KS3Q!sm$!s+5!v\$2EQ1!#OZ&O2S3Rg00\nS3S!v2-hO2S3T!sW'FO2S3U!zl$!sL/!}{$!wX&4O2S3V!sI51!sI,3!}:+W!sN,g00]QS3X!sY$!w\%LQ1:O3S3Y!s7-;!sX%!u6+!so&Z!s=%P!uV'!tH%M!t@'!{K$[O3Q3HO3!vg'8Q!x=XQ!x8X!vl%RO2S3\Q!x>1S3]!xAHQ3W!uX4\Q3ZO3S3^!v1,!#@B+3_O2S3`!uhOA!uQVEQ3FQ3U!t3&S3a!sVBUQ3JQ3T!|i+!tc~R!t3&!sSBR!t`<!s]@!|_/V!wX'TQ!{</Q!{732Q2GO1O3Q3MO3S3b!x-$O3S3c!xJ$[!wq+!s$'g00^4!tT,@O2S3dg00^Vf0f2Q2=g00_HS3eg00_hS3fO2Q1VQ!s6$`Hf0f2O2Q3fO!s[$a4!zE$ef1O3O4S3gi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x!#Ub$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<Q1!#AH:!#IM&!#Mk$f!#Mj&Q23g00aSS3h!#KV&!#Ob&!s%'f6!#Q#$!#KS&FQ2!vC$!s2&1!#Nu$Q28O2!#P+'f5O2f9!#Or-nQ!t0'S3i!t3%f!#P\'R!sV5cQ!#KC'hO2O2S3jQ3j!tl/f5!tf&6!tZ'1GQ2K!#Fp$3kf7O2S3lO2f8!s|'!s+>125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0f?fFQ1iQ1ff@fGQ1PQ1^f>fEfLfOfPO=i2=7__arith!xw$=i2>7__sat20!s7$>i2?!s7%18!s7$?i2@!s7&6!s7$@i2A!s7&4!s7$Ai2B!s7&3!s7$B!s='C!s=&5!s7$C!se'D!s=&7!s7$D!t5'E!s=&9!s7$E!t]'F2H!t6%Fi2G2H!sD%Gi2H2r!u%%Hi2I2q!s2%Ii2J3H12!s3$Ji2K3H11!s3$Ki2L3H1!sM%L!sk'M2H!u]%Mi2N1r!s1$Ni2O1q!s1$Oi2P2H!tv%Pi2Q2H!uz%Qi2R2H!uM%R!tk'S2H!uv%S!zj1^!x}%!#X<&3mQ1FQ3kQ1S!s6%n!#T},T!#S\%S3oO3g00b!#ES$nQ1a!#`h%3n!t%$!#Ty%f0!#`J2Q1lQ1pQ1rQ1uQ1wQ1xQ1zQ1{Q1}Q!#Z_7!t^'!#Yt&!su$!#Yt']!#Yt$3p!#Yt-!sY+!#Yt$3q!|>']Q1OQ3q!sk$O2Q1W!s3,!#Yt-!s;&!#O7&]O2S3r!#Yt2!t3+!#Yt$3s!sO&t!s_%3t!t#&!s}'vQ!sI&!s}$]!#Yt/]!sz34!sz%u!sz&vO2Q1dQ3v!#Yq3!sI&Q3p!#Yq/!so+5O2S3wO2S3x!tK&!#Yt/!s<'!se,!tV16O2S3yO2S3z!sO&z!#Yw-!s<'!s_/3l!wl+Df5!#Qg0!w=%3r!#Ya%!#YW'!s>$S3{Q2AQ2CQ2IQ2MQ2QQ!#VW+\!#VW/\!sl$!#5m&|!t_&!#Si/\!#VO@]!#VO2UQ2XQ2YQ2[Q2cQ2WQ2dQ3|Q2e!#S69<Q2fQ!#P1+w!#NR9X!#De$}!#O>&mO2S3~O3Q!#Q6$!#O<,!#Ng&2zO3S40!s='r!t#12Q!#P4$!s:%xQ2y!#O=3!th2!s^'2w!#Q;2vQ!tX8!tJ,!#T;%Q33!ss1}!ss%3~!#Pa=Q!#P\%Q!#PW3Q39f6Q!#PF44O2S41!#PF33O2S42f6Q3:O4O4Q!#P:%!#CKuV!#E0&43!sVBVQ3J!#BJ,=O3S44!#E>L!#Iel44Q!#NrU!#E$0W!#E$,R!#E$-bQ!#NA&!#J'044Q3HO3Q3V!#LRe!#KYJR!#KY6UO3Q!#K>~!#K>-W!#IYHW!#IY1S45!uXJV!uX$W!#Hg1Q3dQ3gpB212!#>t$!#=Z$!#Fn$!#Ff$!#F^$!#FV$!#FN$9!#Fp$Q!#4f43{Q3pQ!#F36f3!#DE%4!#7K$wO!#Em']f7O2f!#;k-!#Ea'5!#Ea+6O2f7!#Ea0!#Ga$4O2Q1gf4!#ug'!#FC$f5!#E6?!#E0Cf0f=fCf!#u[$^f<f;fBfIfLO:!v@$=!s+$?!s+$@!s+$A!s+$B!s2-C!sD-D!sV-F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!sJ-M!s+$N!s+$O!s+$P!s+$Q!s+$R!sz-SQ1WQ3nQ1[O2g00bLQ3ng00ce!#u6&Q1j!#:B&!s4$!s1%S!#:M,000!#;h0!#:Y-\Q2^Q2_Q2a!#BG&!#x?%!#<w$g00dVO!#nu$3Q1tg00e<g00eX!#v^'46eQ46f0Q2OQ2Nf5f0f1O2i2T1!#m$$TQ2NQ2`!wJ$Tf6!#gz%]f3!sW&:!sW%!sR-Z!sR&;!sR&Wf6!sR&?!sR4R!sR&@!#hz8!#:z7}!#;Z/y!#:o'!sM+!#d_'s!sP$!#<e5!#h+$RO2!sc$!sB'}!#<s,s!#;0/!#<V+!so8!$+z?!#Y1$!s%t3_O1!s$[S47!s;78!#gw$rO!#>>1!#@l&!sG&!wD/!u|I2EQ!t@7!st%~!st+34Q!#km+!w@$!#?HD!#?=$f2Q!#?1%42!#>r\!#\OH\!#>7c!#_}V^!#=3$!#;?J!#9|-!u{P!#ABI!#]j6!#<Z\c!#<ZHc!tI$Y!tI+!#;zZQ1!#[863O2S49Q1gf3!#~+&!#;='3!#;=+4O2f5!#;=0!s\+!#Yx$4:Q4:!#PM,EQ1Ef4!#<\%5!t#%yO2S4;O2Q1gQ4;Q1K!#OM+!#;dLf0Q1oQ1S!#;X%;f<fEfFO!#V@$=i2U6__sat!#WI$Ui2V!s6%!sF%Vi2W2z!#Ym$Wi2X!sB%!#VZ$Xi2Y!s6%!#V^$Y!sL'Z!s<%!#Vh$Zi2[!s6%!#X_$[!sL%!up,3n!uW%3n!uW&e!#;f4!s`-Z!t:-X!tr%!s+$Ui2\!#Z&%!#X}$\O2O6Q3of0O!tn%S!#R+,WQ1`!$8T1ei2]2H!y1%]i2^2H!#Yz$^i2_2H!sz%_i2`1!#>:$`Q10Q1UQ1BO2g00gU!s3%!#4:&!#46+!#4&$!#3t+!{PF!z1%BO2!{X+!zy9Q2Vf!tg%=O3O6Q1@g00h>!$As8O6O3o").
Qed.
End merge.
