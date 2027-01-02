(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/cjson/cjson_read_fuzzer/proofs/lib/A/F_fmt_fp_lib.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 166 lines of code is new or changed and 27 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P Require Import F_fwritex F_pad F_fmt_fp_calls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fmt_fp_lib () := KReplay.lz_vm "##NuI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3opp!sC=powK!t]?2!sD=8positive!sKI3!sKG1!uY>tC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4GzFP3Lib7ZBridge;Z_to_bv_eqmC45stdpp9bitvector;definitions8bv_swrap!vW>N02!skA;bv_unsigned!sPA7!tg&C!y-78eq_ind_r!vV<6modulo!yl82eq!yk>3sub!sC=add!sC<7div_mod!u%83not!z1@!xr=3mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!wF;1!w`29Datatypes:comparison!wl>7!sL%!~^=>pow!uq$nonneg!xw84True!t3>:pow!sf&K!t};4list02I4!sj&9micr!v1$:ZM!s1';!t#%!}s$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K5!sOK7!v+N4!sR67EnvRing3Pol02!sGC3!sGC!uWL4!~'@3!uLN2!sRN1!zFB!|e=!sF%!z:76VarMap1t!u+8!sD,!{J7!sD,!t$75Tauto8GFormula08I!v{C7!sQ'0C!su;5eKind!u^=uni!t\?4kind!xU8!t|35!sJF4K!uHL1!z9>5PExpr!z;F3Op2!{'@!sp&!}}=!v>%!t8J5!sm<6option!z{8!vC37!t;I!v?F!upF5!sIE4!sIE6!sIE7!z`<8B!up&!sH6!~7-CZ!sT$Checker_sou!{=?bool00K!sFA1!t@A=!t@0!sR6!~,&4f!|p5!#;x$5False00!#Ejs2SF;SFW1_lemmas:swrap32_eq!#F}w6MStateA!#Eb&_lit_wrapI!#Ek?2bv!urv3Lib3Mem4sx32!#Dk8iff!#GU@D!#H#,_in_range!sYA:bv_modulus!#C,73and01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.


Ltac hyp :=
  lazymatch goal with
  | |- rw_cells _ ?m ?A ?cs =>
      match goal with H : rw_cells _ ?m' ?A' ?cs' |- _ => constr_eq m' m; constr_eq A' A; unify cs' cs; exact H end
  | |- ?G => match goal with H : ?T |- _ => constr_eq T G; exact H end
  end.
Ltac showregs := let x10 := getreg 10%Z in let x11 := getreg 11%Z in let x12 := getreg 12%Z in let x13 := getreg 13%Z in let x14 := getreg 14%Z in let x15 := getreg 15%Z in let x16 := getreg 16%Z in let x17 := getreg 17%Z in let x5 := getreg 5%Z in let x6 := getreg 6%Z in let x7 := getreg 7%Z in let x8 := getreg 8%Z in let x9 := getreg 9%Z in let x18 := getreg 18%Z in let x19 := getreg 19%Z in let x20 := getreg 20%Z in let x21 := getreg 21%Z in let x22 := getreg 22%Z in let x23 := getreg 23%Z in let x24 := getreg 24%Z in let x25 := getreg 25%Z in let x26 := getreg 26%Z in let x27 := getreg 27%Z in let x2 := getreg 2%Z in
    idtac "a0=" x10; idtac "a1=" x11; idtac "a2=" x12; idtac "a3=" x13; idtac "a4=" x14; idtac "a5=" x15; idtac "a6=" x16; idtac "a7=" x17; idtac "t0=" x5; idtac "t1=" x6; idtac "t2=" x7; idtac "s0=" x8; idtac "s1=" x9; idtac "s2=" x18; idtac "s3=" x19; idtac "s4=" x20; idtac "s5=" x21; idtac "s6=" x22; idtac "s7=" x23; idtac "s8=" x24; idtac "s9=" x25; idtac "s10=" x26; idtac "s11=" x27; idtac "sp=" x2.


Lemma le8_lit : forall z, (0 <= z < 2^64)%Z -> Z_to_le_bytes 8 z = le8 (Z_to_bv 64 z).
Proof. intros z Hz. rewrite <- store_bytes_8'. rewrite unsigned_lit by lia. reflexivity. Qed.
Lemma le4_lit : forall z, (0 <= z < 2^64)%Z -> Z_to_le_bytes 4 z = le4 (Z_to_bv 64 z).
Proof. intros z Hz. unfold le4. rewrite unsigned_lit by lia. reflexivity. Qed.
Ltac fix_litstore :=
  match goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) => rewrite (le8_lit z) by lia
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?z)) _) => rewrite (le4_lit z) by lia
  | _ => idtac
  end.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac zstep0 := zs.


Ltac name_cb n H := match type of H with context [CB n ?l] => let j := fresh "jk" in set (j := l) in H; clearbody j end.


Lemma shl52_land64 : forall f, (0 <= f)%Z -> Z.land (Z.shiftl f 52) 18446744073709551615 = (4503599627370496 * (f mod 4096))%Z.
Proof.
  intros f Hf. rewrite land_W64, Z.shiftl_mul_pow2 by lia. change (2^64)%Z with (4503599627370496 * 4096)%Z.
  change (2^52)%Z with 4503599627370496%Z. rewrite Z.mul_comm, Z.mul_mod_distr_l by lia. reflexivity.
Qed.
Lemma land_bit11 : forall f, Z.land f 2048 = (2048 * ((f / 2048) mod 2))%Z.
Proof. intros. change 2048%Z with (2^11)%Z. rewrite zb_land_pow2 by lia. reflexivity. Qed.
Lemma land_bit0 : forall f, Z.land f 1 = (f mod 2)%Z.
Proof. intros. change 1%Z with (2^1 - 1)%Z. rewrite zb_land_mask by lia. reflexivity. Qed.

Lemma signbitl_range : forall x, (0 <= signbitl x <= 1)%Z.
Proof.
  intros. unfold signbitl. pose proof (hi64_range x). rewrite Z.shiftr_div_pow2 by lia.
  split; [apply Z.div_pos; lia|]. apply Z.lt_succ_r. apply Z.div_lt_upper_bound; lia.
Qed.

Lemma fpclassifyl_range : forall x, (0 <= fpclassifyl x <= 4)%Z.
Proof. intros. unfold fpclassifyl. repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia. Qed.


Lemma sx32_lit : forall e, (-2^31 <= e < 2^31)%Z -> sx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_lib ()) [] "#$&'p%1p%2p%3p'2g0000S10g000NS11g000iS12g001Eg001bS13g002?S14g002]S15g003BS16O1O1S17Q!s@$3gS18Q!s%,!sD&9!s,%:O1S1;O2S1<O1S1=f0O2g004LS1>f0Q1<O2!s7%hg006QS1?g0078S1@Q15!s%1!t#&AO1!s/%BO1S1Cg007VQ!sU&!s9$DO1S!u:$8@Q1Ef1O2S1FO2S1GO2f1g008fS1HQ!ur$9DS1If1Q13Q!uF$Q1DO!sW$JO2S1K!sK&dS1LQ10Q1IQ1?Q1Cf0O2Q1JO2Q1If!s0%S1MO3i201zpB0120Q!t0':>S1NQ1Ig00:[S1OQ1K!t6$5!s%mD!v0%!s$OS1PO1S1QO2!t['!s6$RO1S1SO2Q!s@%0Q!un'f0!uf&MO3!uW%g00;8S1TQ!uT$Q1OQ!vg%!uQq!s%8!tt$U!u[E!s$AS1V!u_+!ui,V!zL$;YS1W!us'Vg00<2S1XO3S1YO1S1Z!sA'!uq-!sb%!sv2S1[Q1Og00<PS1\!sq&mS1]Q1[!sV$!yY$!s3,O3pB1000g00=JS1^!s@'Q1>Q1X!s1$S1_Q11Q12!s7$I!tR03!tR9`!s_&a!so&a!t<&!t:+>1S1bQ!sN&!sI$VQ1XO2S1c!t:$!s7%!t:14!t:9d!t:&eO2!tr$e!so$!t:/XS1fQ!sN&Q1Y!vi']!t+05!t+9g!s=&X!vG-?>S1hQ!sA+!sw+!t}16!sw9i!s=&i!sw'!tW$!s<'!sl47!sl7!sS,Tf8!s3&!y8&f9!s_$\!v^$]f9!w?&Q1I!s2+!tG,^!s:&Q!xP1f:!vq&jO!wb%j!s`&!s^'b!sH&Q!wt1f;!s^&kO!wQ%k!wQ0Q1f!sH&!wK/f<!w$3Q1h!s;+!vz,f=!s9$f=!vV-!s:&!sG&>!v5-Q1Of0!vT/!|j+S!t8$S1lO1!s9'Of1!wc&m!v['S!w\$m!sc$!v\$!s3,!v]-!s;'!|;'SO2S1n!|;1Of!xh'o!sG&p!sW&p!sw&!vt+Q!sI&!sD$!tv$2!v}'S!sr&3!sr&q!sr&r!w0&r!w03Q!sI&Q1l!{V-Of4!sg&s!sD&!w</Q!s<+l!{9-Of5!sZ&t!sD&t!zy0!s<'!sT'6!w=/0f5g00?dS1ug00@>S1vg00@dS1w!vP'O2Q1neO1!vU+!#;2$>f0!sE&f=Q1uQ1vQ!sZ&!{7&_eS1x!s]/8!s]%!{w%O2fEQ!sF1@!sF%@!sF&g00AEQ17Q1;O!x0+7O2S1y!x,'!s?-<!vz'S1z!us'2!sY,{g00AmS1|g00BI!s|%f1O3pB0000i212HapB0121Q1{Q1|!sc'!s}+pB1121f1!ua17!ua%y!v=$z!w&$!s%3g00BmS1}g00CMS1~g00D9S20g00DeS21!sI%ENS22!s1%F7S23Q!s%=g00FVS24O1O1S25O1S26O1S27O1S28O1S29O1S2:O1S2;O1S2<O1S2=O2S2>Q!t>$Q!t9$Q2<O2S2?!s4';O2S2@O3O3Q2!sI+4O2S2A!s7$!s`/!tY%=O1S2BO1S2CO2S2DQ!uD'G5S2E!s1&^S2F!v$$4Q!#DC/!s%h:O1!s$US2GO1S2HO1O2S2I!uJ'9O2S2JO3Q!u1$Q!s?,8O2S2KO3!v9+Ag00HGS2Lg00I3S2M!uV$Ag00ITS2N!uo%J5S2O!uo'UO1S2PO2Q16Q!s<,!#GA&O2O4!t%&!v_&JVS2Q!tK$O!s7%K?S2R!sU%2S2S!wN1CO1S2TO1S2UO2S2VO3!wt'!sj%SQ2@O3Q!u:%!x::3Q2!ts$WO1S2XO1S2YO2S2Z!sp4!s[%WO2S2[O3S2\!sH4DO3S2]!sP':O2S2^!v\-!tJ24!uI%_Q2AO3S2`g00K]S2a!sO'!wS%!yY$2PO2S2b!sP$!sE61VO2S2c!t&'6O2S2d!sP9SO2S2eQ!x]%!t_2YO1S2fO2S2g!sB'!u|+VQ2>!uA%!s$%g00LIS2hO2!s$%!uW-_!sZ-!t&%TO2S2i!y\,Q2LQ!yR&5!x{,S2jQ!yZ$!y?'S!yM/2R!|,O!s%V5Q15Q2GO1!s$f!{=1!y8-ZO3S2k!yq:BO2S2lO3Q!#4;,!zn5fO!vJ$mO2S2n!sp4g!xF,\!wy+!sp$`!sv:mO1S2o!zJ%p!sG'[Q2V!s`%!zM2bQ2_!yp3e!zV6e!t3'7O2S2q!sE,@!tR1oO2!s7'g!tB&!s$'Q!yt,!yv0!{5/!#Mx~!#Mx%8!s+|!{\&rO1!s$US2s!s/'tO1!s$b2!xC6!#:Y,!t9&2S2uQ!x9/!sO%u!{<$!s:4VO3!s4-!#3B,!~a32r!~T1Q!#8{1!}I$!|_3p!{_4n!tR,kQ2D!t:'!z}+A!uU9!v\$!uv1!zW%5O2!#;V,^!zS2!{~4c!#7l%v!{m4dO3S2w!z{~!z{>2H!xjD!s$E2!#8|/^!s/'!#4&'ZQ!#8&$!vA13!}n$!s+/2O2Q1}Q1~!x6-!#Bv'K!x9-d!y?:!#8m17!#8m4!uf&!yD3V!s/']!zH&!sB-i!uO-qO3O3S2x!#6-&!xR+!xD+!x6+\!sf4l!u8-?O3S2yO!#4y6!te:!s/%y!tR&!tp&!tWG!z=+q!{$3X!#6Y+[!s/'D!#9R%!tg6!wl%g00M5Q1~O1O!#=|$MU!s4$g00N5S2z!sl$z!#By$NSS2{Q10f4O2f2Q!s2%6O2O4f1!sK%!s:&5O2f3!s2&7!wd$4g00O1Q10!t$$OOS2|g00P3S2}!s;'P^S2~g00Q=S30Q30g00Q]S31g00R=S32Q!sQ&Q2~Q!sG$Q!sB%aS33!sB:SES34!u2%T0S35Q10!#Zz$36g00TSS37g00U:S38!sA$AO2S39!t{$U]S3:O7Q!t&9Q!s}$Q39g00V=S3;Q!t'&SO2S3<O4Q3:O7O7g00VdS3=Q3!sg$|!sr8!s=9g00WFS3>!tM9!td@<g00WjS3?Q36!tY'6Q!tT'!sb?g00XQS3@!sm$!v2%!#:V%2S3A!u['QO2S3BO3Q3?Q!sR$g00Y4S3C!tL%!s`'9O2O3Q39O3!tS'8Q!v%B!xT9!ueB6Q37Q3A!t3&!sSBAQ!ws,VO2S3D!ws+Q!wnXQ!wiXDQ!wd1S3E!wgH!vz'8!w\+F!wL+Q!wG&D!sK&2j!wG%A!wG~!wG-!tg%6O2S3G!wRIG!wR$!wGeE!{BKYW!tF$9Q!z|0!vV4r!vV%G!vV~!t^%Z:!s-&]!tO$!zT%7O2Q1@!#UH$3S3HO2!v}$F!vrIF!vr$H!vr5!wQD?!|R,O8!s$/g00[@!sc+31O2g00[bf0f2Q1ug00\TS3Ig00]4S3JO2Q1LQ!s6%Tf0f2O2Q3JO3dg00^!w5$1Xf1O3O4i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x!#qU$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;!tk$!s%5!#`D&3O2S3KQ1>f3!#ae'lg00^_S3L!#_p&!#c3$q!#f<'f8O2f5!#f&-1Q!sk+!#av%YQ!sf'S3M!#j[%6!#j['f9!sh5!t_%4!#a}$4!so'!sc'Q1Nf9!#H#%!sk':O2f6!sk5=!#c2,<!t\%!tM$7f8!sQ'!s+J125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;f0f8f?fFf7fMf>fEf6f=f5fDf4fKfLO>i2<7__arith!xe$<i2=7__sat15!s7$=i2>!s7&4!s7$>!s='?2H0!s2$?i2@2H!sU%@i2A3H1!s?%Ai2B2r1!s2$Bi2C2q!s2%Ci2D3H13!s3$Di2E3H12!s3$Ei2F3H1!sM%F!sk'G2H9!s2$Gi2H2r!t'%Hi2I2q!s2%Ii2J2H8!s2$Ji2K2H7!s2$Ki2L2H6!s2$L!tn'M2H!u@%Mi2N1r!s1$Ni2O1q!s1$Oi2P2H!tj%Pi2Q2H!ti%Qi2R2H!th%R!s+$?i2S1H!s1$S!#}C$Q1K!}d$_<Q1KO1O6Q1Gg00`gf1O1O6O3Q1Lg00bUQ1EO1g00c8Q1FO1Q1FO3ei2T2He!|&$Ti2U1!s1%Uo").
Qed.


Ltac unwrapK K := rewrite ?land_W64 in K; change (2^64)%Z with 18446744073709551616%Z in K.
Ltac mlia := Z.div_mod_to_equations; lia.
Ltac dlia := first [lia | match goal with |- ?g => idtac "LIA FAILED:"; idtac g; fail 1 end].

Lemma fother : forall (F : bvmap 5 word) (v : word) (k : reg),
  bv_unsigned k <> 10%Z -> reg_get (bvmap_set 10 v F) k = reg_get F k.
Proof.
  intros F v k Hk. apply freg_get_other. unfold bv_eqb. apply Z.eqb_neq.
  change (bv_unsigned (10 : reg)) with 10%Z. lia.
Qed.


Definition zb (l : list Z) : list byte := map (fun z => Z_to_bv 8 z) l.





Lemma bytes_le_to_Z_range : forall bs : list byte, (0 <= bytes_le_to_Z bs < 2^(8 * Z.of_nat (length bs)))%Z.
Proof.
  induction bs as [|b bs IH]; cbn [bytes_le_to_Z length]; [cbn; lia|].
  pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb. change (2^Z.of_N 8)%Z with (2^8)%Z in Hb.
  assert (Hs : (0 <= Z.shiftl (bytes_le_to_Z bs) 8)%Z) by (apply Z.shiftl_nonneg; lia).
  split. { apply Z.lor_nonneg. lia. }
  pose proof (Z.add_lor_land (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) as E.
  pose proof (Z.land_nonneg (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) as L.
  rewrite Z.shiftl_mul_pow2 in * by lia.
  replace (2 ^ (8 * Z.of_nat (S (length bs))))%Z with (2^8 * 2 ^ (8 * Z.of_nat (length bs)))%Z.
  2:{ rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  nia.
Qed.

Lemma Z_to_le_bytes_to_Z : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb. change (2^Z.of_N 8)%Z with (2^8)%Z in Hb.
  pose proof (bytes_le_to_Z_range bs) as HR.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 8 ?z) with (z mod 2^8)%Z.
    rewrite <- Z.land_ones by lia. rewrite Z.land_lor_distr_l.
    replace (Z.land (Z.shiftl (bytes_le_to_Z bs) 8) (Z.ones 8)) with 0%Z.
    2:{ symmetry. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
        destruct (Z.ltb_spec0 i 8).
        - rewrite Z.shiftl_spec_low by lia. reflexivity.
        - rewrite Z.ones_spec_high by lia. apply andb_false_r. }
    rewrite Z.lor_0_r, Z.land_ones by lia. apply Z.mod_small. lia.
  - rewrite Z.shiftr_lor, Z.shiftr_shiftl_l, Z.sub_diag, Z.shiftl_0_r by lia.
    rewrite (Z.shiftr_div_pow2 _ 8), Z.div_small by lia.
    rewrite Z.lor_0_l. exact IH.
Qed.

Lemma le4_of_bytes : forall bs : list byte, length bs = 4%nat -> le4 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le4, le_bytes_to_word.
  pose proof (bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 4))%Z with (2^32)%Z in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply Z_to_le_bytes_to_Z.
Qed.

Lemma u32arr_of_u8arr : forall segs m A bs k,
  u8arr segs m A bs -> length bs = (4 * k)%nat ->
  exists ws, length ws = k /\ u32arr segs m A ws.
Proof.
  intros segs m A bs k [Hb Hw] HL.
  assert (G : forall k bs, length bs = (4 * k)%nat -> exists ws, length ws = k /\ u32s ws = bs).
  { clear. induction k as [|k IH]; intros bs HL.
    - exists []. destruct bs; [split; reflexivity| cbn in HL; lia].
    - destruct (IH (skipn 4 bs) ltac:(rewrite length_skipn; lia)) as (ws & Hlen & Hu).
      exists (le_bytes_to_word (firstn 4 bs) :: ws). split; [cbn; lia|].
      cbn [u32s]. rewrite Hu, le4_of_bytes by (rewrite length_firstn; lia). apply firstn_skipn. }
  destruct (G k bs HL) as (ws & Hlen & Hu). exists ws. split; [exact Hlen|]. split.
  - rewrite Hu. exact Hb.
  - rewrite Hlen. replace (4 * Z.of_nat k)%Z with (Z.of_nat (length bs)) by lia. exact Hw.
Qed.

Lemma u8arr_of_u32arr : forall segs m A ws, u32arr segs m A ws -> u8arr segs m A (u32s ws).
Proof. intros segs m A ws [Hb Hw]. split; [exact Hb|]. rewrite u32s_length. replace (Z.of_nat (4 * length ws)) with (4 * Z.of_nat (length ws))%Z by lia. exact Hw. Qed.




Definition wnth (ws : list word) (i : Z) : word := nth (Z.to_nat i) ws (Z_to_bv 64 0).
Definition wval (ws : list word) (i : Z) : Z := (bv_unsigned (wnth ws i) mod 4294967296)%Z.

Lemma nth_error_wnth : forall ws i, (0 <= i)%Z -> (Z.to_nat i < length ws)%nat -> nth_error ws (Z.to_nat i) = Some (wnth ws i).
Proof. intros ws i Hi Hl. unfold wnth. apply nth_error_nth'. exact Hl. Qed.

Lemma wval_upd_same : forall ws i v, (0 <= i)%Z -> (Z.to_nat i < length ws)%nat ->
  wval (upd ws (Z.to_nat i) v) i = (bv_unsigned v mod 4294967296)%Z.
Proof.
  intros ws i v Hi Hl. unfold wval, wnth.
  pose proof (nth_error_upd_same ws (Z.to_nat i) v Hl) as E.
  apply nth_error_nth with (d := Z_to_bv 64 0) in E. rewrite E. reflexivity.
Qed.
Lemma wval_upd_other : forall ws i j v, (0 <= i)%Z -> (0 <= j)%Z -> i <> j ->
  wval (upd ws (Z.to_nat i) v) j = wval ws j.
Proof.
  intros ws i j v Hi Hj Hij. unfold wval, wnth.
  destruct (Nat.lt_ge_cases (Z.to_nat j) (length ws)) as [Hl|Hl].
  - pose proof (nth_error_upd_other ws (Z.to_nat i) (Z.to_nat j) v ltac:(lia)) as E.
    rewrite (nth_error_nth' ws (Z_to_bv 64 0) Hl) in E.
    apply nth_error_nth with (d := Z_to_bv 64 0) in E. rewrite E. reflexivity.
  - rewrite !nth_overflow by (rewrite ?upd_length; lia). reflexivity.
Qed.
Lemma wval_range : forall ws i, (0 <= wval ws i < 4294967296)%Z.
Proof. intros. unfold wval. apply Z.mod_pos_bound. lia. Qed.




Lemma div1e9_magic : forall x, (0 <= x < 2^64)%Z ->
  Z.shiftr (Z.shiftr (Z.shiftr x 9 * 19342813113834067) 64) 11 = (x / 1000000000)%Z.
Proof.
  intros x Hx. rewrite !Z.shiftr_div_pow2 by lia. rewrite Z.div_div by lia.
  change (2^64 * 2^11)%Z with (2^75)%Z. change 1000000000%Z with (512 * 1953125)%Z. rewrite <- Z.div_div by lia.
  change (2^9)%Z with 512%Z.
  set (y := (x / 512)%Z). assert (Hy : (0 <= y < 2^55)%Z) by (subst y; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  clearbody y. clear x Hx.
  Z.div_mod_to_equations. nia.
Qed.

Lemma sx32_zero : forall w : word, bv_unsigned (sx32 w) = 0%Z <-> (bv_unsigned w mod 4294967296 = 0)%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_lib ()) [] "#$#up%1p%2p%3p'2g00bUg0078S10g002]S11Q!s%1g003BS12O1O1S13O1!s/%4O1S15O1S16O1g008fS17g0000S18g009DS19g006QQ10Q14!sK$7VS1:Q16f0O2S1;O2S1<g001bg002?S1=!tA$!t9$Q1=Q15O1O2S1>O2Q!s{$dVS1?g009dS1@Q18f0g00<2S1AO3Q!s8$Q19Q!t1%!s`$BQ!sz&!s%n5!uy%!s$OS1CO1S1DO1S1EO2Q1AO3S1FO2i201zpB0120Q17!u[%:>S1GQ!v[$:[S1HQ1;!u<$!si$IO2Q!si%!s0$8Q1?!uo+f0Q!vI%!v+$FO2!t#%g00do!w;&g000NS1Jg000iS1KQ1AQ1;!s>$4LS1LQ1;g00ebQ16O1O2!s?$fK!vy-G!s+$HQ1BQ!tZ3!w/t!s%5D!w1E!s$CS1M!wG+N!yJ32O2S1OQ!wj+pB1000Q1F!ux7O!ux2S1PQ!t'+!s`'Ng00;8S1QQ!s~&g00;YS1R!sx'E!tZ&SO1S1T!s<'!t\$3O2S1UQ1Hg00<PS1VQ1Eg00<mS1WQ1U!su$O2!t]$!s3'!tG'g00=JS1X!s@'Q1L!xY$EO2S1YQ1JQ!xj&!up'4O2S1Z!sG&[!sW&[!s|&!sz+>1S1\Q!sN&!sI$!u5$2S1]!sz$!s7%!sz'5O2S1^!sz&_O2!tB$_!sW$!sz/XS1`Q!sN&Q1S!uy'W!sl&6O2S1a!wZ3g00?>S1bQ!sA+S!x;37O2S1c!sD&c!wY,WQ!s<+!sT-8O2S1d!s>,Q!xX-!sG$9!xU+e!xb,!x_&!x<+M!x<&fO1S1g!s<'!so1:!so+h!v:&i!s6&j!sK$V!sm$WQ1j!t+$!xP&!s3'!u>,X!s;'!xK'MO2S1k!xK1!tI1;!tI+l!tI&m!s6&n!se&o!su&o!t=&!t;'\Q!sI&!sD$M!xd&p!xd'M!t;6<!t;+q!t;&r!s6&s!t;&tO!y&%t!y&0Q1`Q!sI&Q1f!x}-!t,1=!t,+u!wV,S1v!}:5bQ!s<+f!~#7!su$>!sh+w!t|&x!s6&y!sb&y!yY0!s<'!sr7?!sr&!so&z!yA/!yq%!sP'@O2S1{!#3O-!~a+!sI'!w/$|!tZ&}!y8'E!tS$}!s[$O!y8%!s3'!y80!s;%Q!~R3!t''BO2S1~!t'%20!t~%21O!xT$21!sw&!xr,!sI&Q!~M3!su'CO2S2!vf&23!su&4O!xT$24!xT4!sI&!~S1!sr'DO2S25!sr&6!sO&!xD0!s<+!~Y/!se'!tI$7!se&8!sO%28!x1/!s<'!s_2FO2S29!wY/8f5g00?dS2:g00@>S2;g00@dS2<!#6S&!w%$eS2=O1S2>!w2+f0!vi$f!vU%O2S2?f=Q2:Q2;Q!sc&!~@&keS2@O1!s`,8O2S2AQ1Lf8!sK&fEQ2=!sI/@O2S2BQ1Lf@!tS+8!s%5g00BmS2Cg00CMS2Dg00D9S2Eg00DeS2F!sI%JVS2G!s1&5!s-%K?!#Bj$2S2Hg00ENS2I!s@%F7S2JQ!s%1g00FVS2KO1O1S2LO1S2MO1S2NO1S2OO1S2PO2S2QO3S2RQ!tE$Q!t@$Q2HQ!t#$Q2OO2S2SO3!sE'!s<%MO2S2T!s:1LO2S2U!sg4JQ!tO$2S2VO3O3O3S2WO3O3Q2E!sf1JQ2PO1S2XO2!s?'Q!tc4T!tX,UQ!sx'O3g00K]S2Y!sB'V!s{'KO2O3S2Zg00LIS2[!}D$2g00M5S2\Q2DO1!sd$MUS2]!s5$g00N5S2^!se$^!v{%NSS2_Q18f4O2f2Q!s2%6O2O4f1!sK%!s:&5O2f3!s2&7O2O4O4S2`g00O1S2aQ18!t-$OOS2bg00P3S2c!s;'P^S2dg00Q=S2eQ2eg00Q]S2fQ2bQ!sL&Q2dQ!sB$Q2fg00WFS2g!sB:RaS2h!sB:SES2i!uO%T0S2jQ1!},%S2kg00WjS2lQ!s<&AO2S2mO4g00U]S2nO7O6S2og00VdS2pQ2eO1Q!t79Q!t2'XQS2q!s1%U:S2r!t#$1!{-+s!t:'!~u$tO3S2uQ2lQ!sZ'Y4S2v!w$$kQ!sc$g003gS2wQ2w!#K_%!xR%x!sE%!s=$!#Ky&O2S2yO3O4Q!u2$8Q!u&+!vs8!s=<!w,8!uo@!uL'!|8$z!uG$m!tU'6S2{Q!v\JYWS2|!sv$yQ2tO3!v9+Q!v4&zQ!vq+!v/-S2}O3!v/-!w3&~!v&Mg00R=S30!upVmg00TSS31!ti'2O2S32!tH&S33!sfA32g00V=S34Q2k!t}'7!x%[o!w0HQ2s!vx4!z-&Q13O2S35O3Q32!ybO!t=@~!y%0!trI32!y^18S36O8!s$%g00[@!sb,fO2S37g00[bf0f2Q2:g00\TS38g00]4S39O2Q1@Q!s6%Tf0f2O2Q39O3dg00^!#=R$Af1O3O4S3:i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x!#RZ$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:Q!#<E6Q1Sg00^_S3;!#?:$S3<!#CB'f!#D/&!#C4%f7O2S3=f5!#B}-fQ!sa,>!#JJ'f6!sa0Mf7O2f4!s^/!#>>&2!#?C$2!#>;&!tN'f5Q1HQ3=!s\1!s@$6!#Kf$3?!sP,!#B1'!s+>124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:f0f5f<f4fCf;!#B+%KO2S3@fBf:fAf1fHfIO<i2;7__arith!x0$;i2<2H1!s2$<i2=2H6!s2$=i2>3H1!s?%>i2?2r!s2%?i2@2q!s2%@i2A3H14!s3$Ai2B3H13!s3$Bi2C3H12!s3$C!sk'D3H10!s3$Di2E2r!s2%Ei2F2q!s2%Fi2G2H9!s2$Gi2H2H8!s2$Hi2I2H7!s2$I!to'J2H5!s2$Ji2K1r!s1$Ki2L1q!s1$Li2M2H!tk%Mi2N2H!tj%Ni2O2H!ti%O!s+$<i2P2H!tP%Pi2Q1H!z:$QQ1FQ1QQ!#VZ'!#Pc4U!#F&-IO2S3A!yS+Q1WQ3!#E<+9!s3,!#JD-!s;&Q!#PK;Z!t14B!#9c$3C!zB$Q3C!s}&!#JJ+!sI&Q!#P3;^!s{4D!s{&!s8$KQ3E!#JP3!sI&!#O~9a!sx4F!sU&!#JV/!s<+!#Ot7c!sk4G!sU%3G!#J\-!s<'!se3d!se2!sL,QQ!#V8'!#OK'h!#O60h!#I>'i!#O-1!s@%!#O-0mO!#T<$m!s\&!wB,!#U5%!#Nf0rO!#St$r!#St4!#TO$!#NF0!#S\&!#SO0u!sP3xQ1w!#Rw/!#SE$!sB$z!un'{!un3|!un1|!un+9!s3,!uv0|!uv69Q1~!s=$S3H!v%%3H!v%5~!v%69Q2!#TK%3!wi$KQ3I!#QT42!v4525!v47!s<+!#Q?,27!s:%27!#Q&/7!v<,9Q29!s4+2>Q!#P&$!#OH%!#Oa'E!#Oa&!#P+%!#OW'M!#OW;Q2CQ2D!#La,!#M;4XO1S3JO2S3K!#LR+SQ!#MC;3JO1S3LO2S3M!sB&3K!sK'RQ2U!#M0$!s`$Z!tH@JQ3LO1O1S3NO2!tJ+!s|0!s[2NO2S3O!#N;&!tk7NO1!#O,+!sd'3M!uP,!#P~'SQ!sp/!#O$%g00G!#RQ%G^Q1!#V'&UO3Q2ZO3Q!#O/&!s$%Q!#O0'Q!#O'%Q2`Q!#N-%!#D^~!#D^&xQ!#H$NQ!#G{XQ31Q35!#D_'!#DW?5Q!#Gc~!#Gc4u!#Gc6}O3Q35!v6e!#JND!ud$z!udd!#NSHQ!#NN$35!#NN;y!#JI;!#H~+O8Q37Q3:pB212!#An$!#?b$!#G?$!#G7$!#G/$!#G#$!#Fw$8!#G3$!#G'>!#EJ'2!#EJ%3!#F$64O2Q1Lf4!#85&!#GP-4!#GP18O2f6!sk73!sk%3!#5Q&!#GZ-8!#GZ19O2!#H:0!tr$7Q1AO3Q3?!s<%!s+D!#FuPCf;f4Q!#Fk%2!#Fm'=!w/$;!#Ck$!#De$!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!sJ-D!s+$E!s+$F!s+$G!s+$H!s+$I!sz-J!s+$K!s+$L!s+$M!s+$N!s+$!#E?%!s+$P!#E4$O4i2R1R!s9$RQ1<g00_<Q1;O1O6!#I8$g008@Q16Q1<O!#]c$`gQ1<!sG%!#yr'!sP&c8f0O1!#;f%!#B;,;!#;|+O2ei2S1w!tN$So").
Qed.
Lemma sx32_nonzero : forall w : word, bv_unsigned (sx32 w) <> 0%Z <-> (bv_unsigned w mod 4294967296 <> 0)%Z.
Proof. intros w. rewrite sx32_zero. tauto. Qed.

Lemma mulhu_M_range : forall x, (0 <= x < 2^62)%Z ->
  (0 <= Z.shiftr (Z.shiftr x 9 * 19342813113834067) 64 < 18446744073709551616)%Z.
Proof.
  intros x Hx. rewrite !Z.shiftr_div_pow2 by lia.
  split. { apply Z.div_pos; [|lia]. apply Z.mul_nonneg_nonneg; [apply Z.div_pos; lia| lia]. }
  apply Z.div_lt_upper_bound; [lia|].
  assert (x / 2^9 < 2^53)%Z by (apply Z.div_lt_upper_bound; lia). 
  assert (0 <= x / 2^9)%Z by (apply Z.div_pos; lia). nia.
Qed.
