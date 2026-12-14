(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/U/Printf_lib.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 1 of its 117 lines of code is new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Lib Require Export SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Lib Require Export Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P Require Export Layout.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Printf_lib () := KReplay.lz_vm "##M/I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3opp!sC=powK!t]?2!sD=8positive!sKI3!sKG1!uY>tC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4GzFP3Lib7ZBridge;Z_to_bv_eqmC45stdpp9bitvector;definitions8bv_swrap!vR>N02!skA;bv_unsigned!sPA7!tg&C!y%78eq_ind_r!vQ<6modulo!yg82eq!yf>3sub!sC=add!sC<7div_mod!u%83not!z+@!xm=3mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!wF;1!w`29Datatypes:comparison!wl>7!sL%!~Y=>pow!uq$nonneg!xw84True!t3>:pow!sf&K!t};4list02I4!sj&9micr!v1$:ZM!s1';!t#%!}n$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K5!sOK7!v+N4!sR67EnvRing3Pol02!sGC3!sGC!uWL4!~'@3!uLN2!sRN1!zFB!|e=!sF%!z:76VarMap1t!u+8!sD,!{J7!sD,!t$75Tauto8GFormula08I!v{C7!sQ'0C!su;5eKind!u^=uni!t\?4kind!xU8!t|35!sJF4K!uHL1!z9>5PExpr!z;F3Op2!{'@!sp&!}}=!v>%!t8J5!sm<6option!z{8!vC37!t;I!v?F!upF5!sIE4!sIE6!sIE7!z`<8B!up&!sH6!~7-CZ!sT$Checker_sou!{=?bool00K!sFA1!t@A=!t@0!sR6!~,&4f!|p5!#;x$5False00C;!#Eeg7PlainE04GzFP1P:Printf_lib:swrap32_eq!#Fyr6MStateA!#E^&_lit_wrapI!#Eg?2bv00!tZs3Mem4sx32".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope bv_scope.

Section ZLemmas.
Local Open Scope Z_scope.

Lemma zb_land_pow2_bit0 : forall x k, 0 <= k -> Z.testbit x k = false -> Z.land x (2^k) = 0.
Proof.
  intros x k Hk Hb. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec k i) as [<-|]; [rewrite Hb; reflexivity| apply Bool.andb_false_r].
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

Lemma bv_wrap32_eq : forall z, bv_wrap 32 z = z mod 4294967296.
Proof. reflexivity. Qed.

Lemma swrap32_eq : forall z, bv_swrap 32 z = (z + 2147483648) mod 4294967296 - 2147483648.
Proof. reflexivity. Qed.

Lemma swrap32_small : forall z, - 2147483648 <= z < 2147483648 -> bv_swrap 32 z = z.
Proof. intros z Hz. rewrite swrap32_eq. rewrite Z.mod_small by lia. lia. Qed.

Lemma land_mask_small : forall x k, 0 <= k -> 0 <= x < 2^k -> Z.land x (2^k - 1) = x.
Proof. intros x k Hk Hx. rewrite zb_land_mask by lia. apply Z.mod_small. lia. Qed.

Lemma land_W64_small : forall x, 0 <= x < 18446744073709551616 -> Z.land x 18446744073709551615 = x.
Proof. intros x Hx. change 18446744073709551615 with (2^64 - 1). apply land_mask_small; [lia|]. change (2^64) with 18446744073709551616. lia. Qed.

Lemma land_M32_small : forall x, 0 <= x < 4294967296 -> Z.land x 4294967295 = x.
Proof. intros x Hx. change 4294967295 with (2^32 - 1). apply land_mask_small; [lia|]. change (2^32) with 4294967296. lia. Qed.

Lemma land_W64 : forall y, Z.land y 18446744073709551615 = (y mod 2^64)%Z.
Proof. intros. change 18446744073709551615%Z with (Z.ones 64). apply Z.land_ones. lia. Qed.
End ZLemmas.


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

Lemma land_bit0 : forall f, Z.land f 1 = (f mod 2)%Z.
Proof. intros. change 1%Z with (2^1 - 1)%Z. rewrite zb_land_mask by lia. reflexivity. Qed.

Lemma sx32_lit : forall e, (-2^31 <= e < 2^31)%Z -> sx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof.
  ltac2:(KReplay.run1z (kr_t_Printf_lib ()) [] "#$&'p%1p%2p%3p'2g0000S10g000NS11g000iS12g001Eg001bS13g002?S14g002]S15g003BS16O1O1S17Q!s@$3gS18Q!s%,!sD&9!s,%:O1S1;O2S1<O1S1=f0O2g004LS1>f0Q1<O2!s7%hg006LS1?g0073S1@Q15!s%1!t#&AO1!s/%BO1S1Cg007QQ!sU&!s9$DO1S!u:$8;Q1Ef1O2S1FO2S1GO2f1g008aS1HQ!ur$9?S1If1Q13Q!uF$Q1DO!sW$JO2S1K!sK&_S1LQ10Q1IQ1?Q1Cf0O2Q1JO2Q1If!s0%S1MO3i201zpB0120Q!t0':9S1NQ1Ig00:VS1OQ1K!t6$5!s%mD!v0%!s$OS1PO1S1QO2!t['!s6$RO1S1SO2Q!s@%0Q!un'f0!uf&MO3!uW%g00;3S1TQ!uT$Q1OQ!vg%!uQq!s%8!tt$U!u[E!s$AS1V!u_+!ui,V!zL$;TS1W!us'Vg00;mS1XO3S1YO1S1Z!sA'!uq-!sb%!sv2S1[Q1Og00<KS1\!sq%<hS1]Q1[!sV$!yY$!s3,O3pB1000g00=ES1^!s@'Q1>Q1X!s1$S1_Q11Q12!s7$I!tR03!tR9`!s_&a!so&a!t<&!t:,lS1bQ!sN&!sI$VQ1XO2S1c!t:$!s7%!t:14!t:9d!t:&eO2!tr$e!so$!t:->SS1fQ!sN&Q1Y!vi']!t+05!t+9g!s=&X!vG-?9S1hQ!sA+!sw+!t}16!sw9i!s=&i!sw'!tW$!s<'!sl47!sl7!sS,Tf8!s3&!y8&f9!s_$\!v^$]f9!w?&Q1I!s2+!tG,^!s:&Q!xP1f:!vq&jO!wb%j!s`&!s^'b!sH&Q!wt1f;!s^&kO!wQ%k!wQ0Q1f!sH&!wK/f<!w$3Q1h!s;+!vz,f=!s9$f=!vV-!s:&!sG&>!v5-Q1Of0!vT/!|j+S!t8$S1lO1!s9'Of1!wc&m!v['S!w\$m!sc$!v\$!s3,!v]-!s;'!|;'SO2S1n!|;1Of!xh'o!sG&p!sW&p!sw&!vt+Q!sI&!sD$!tv$2!v}'S!sr&3!sr&q!sr&r!w0&r!w03Q!sI&Q1l!{V-Of4!sg&s!sD&!w</Q!s<+l!{9-Of5!sZ&t!sD&t!zy0!s<'!sT'6!w=/0f5g00?_S1ug00@9S1vg00@_S1w!vP'O2Q1neO1!vU+!#;2$>f0!sE&f=Q1uQ1vQ!sZ&!{7&_eS1x!s]/8!s]%!{w%O2fEQ!sF1@!sF%@!sF&g00A@Q17Q1;O!x0+7O2S1y!x,'!s?-<!vz'S1z!us'2!sY,{g00AhS1|g00BD!s|%f1O3pB0000i212HapB0121Q1{Q1|!sc'!s}+pB1121f1!ua17!ua%y!v=$z!w&$!s%3g00BhS1}g00CHS1~g00D4S20g00D`S21!sI%EIS22!s1%F2S23Q!s%=g00FQS24O1O1S25O1S26O1S27O1S28O1S29O1S2:O1S2;O1S2<O1S2=O2S2>Q!t>$Q!t9$Q2<O2S2?!s4';O2S2@O3O3Q2!sI+4O2S2A!s7$!s`/!tY%=O1S2BO1S2CO2S2DQ!uD'G0S2E!s1&YS2F!v$$4Q!#DC/!s%h:O1!s$US2GO1S2HO1O2S2I!uJ'9O2S2JO3Q!u1$Q!s?,8O2S2KO3!v9+Ag00HBS2Lg00HnS2M!uV$Ag00IOS2N!uo%J0S2O!uo'UO1S2PO2Q16Q!s<,!#GA&O2O4!t%&!v_&JQS2Q!tK$O!s7%K:S2R!sU%2S2S!wN1CO1S2TO1S2UO2S2VO3!wt'!sj%SQ2@O3Q!u:%!x::3Q2!ts$WO1S2XO1S2YO2S2Z!sp4!s[%WO2S2[O3S2\!sH4DO3S2]!sP':O2S2^!v\-!tJ24!uI%_Q2AO3S2`g00KXS2a!sO'!wS%!yY$2PO2S2b!sP$!sE61VO2S2c!t&'6O2S2d!sP9SO2S2eQ!x]%!t_2YO1S2fO2S2g!sB'!u|+VQ2>!uA%!s$%g00LDS2hO2!s$%!uW-_!sZ-!t&%TO2S2i!y\,Q2LQ!yR&5!x{,S2jQ!yZ$!y?'S!yM/2R!|,O!s%V5Q15Q2GO1!s$f!{=1!y8-ZO3S2k!yq:BO2S2lO3Q!#4;,!zn5fO!vJ$mO2S2n!sp4g!xF,\!wy+!sp$`!sv:mO1S2o!zJ%p!sG'[Q2V!s`%!zM2bQ2_!yp3e!zV6e!t3'7O2S2q!sE,@!tR1oO2!s7'g!tB&!s$'Q!yt,!yv0!{5/!#Mx~!#Mx%8!s+|!{\&rO1!s$US2s!s/'tO1!s$b2!xC6!#:Y,!t9&2S2uQ!x9/!sO%u!{<$!s:4VO3!s4-!#3B,!~a32r!~T1Q!#8{1!}I$!|_3p!{_4n!tR,kQ2D!t:'!z}+A!uU9!v\$!uv1!zW%5O2!#;V,^!zS2!{~4c!#7l%v!{m4dO3S2w!z{~!z{>2H!xjD!s$E2!#8|/^!s/'!#4&'ZQ!#8&$!vA13!}n$!s+/2O2Q1}Q1~!x6-!#Bv'K!x9-d!y?:!#8m17!#8m4!uf&!yD3V!s/']!zH&!sB-i!uO-qO3O3S2x!#6-&!xR+!xD+!x6+\!sf4l!u8-?O3S2yO!#4y6!te:!s/%y!tR&!tp&!tWG!z=+q!{$3X!#6Y+[!s/'D!#9R%!tg6!wl%g00M0Q1~O1O!#=|$MP!s4$g00N0S2z!sl$z!#By$NNS2{Q10f4O2f2Q!s2%6O2O4f1!sK%!s:&5O2f3!s2&7!wd$4g00NlQ10!t$$OJS2|g00OnS2}!s;'PYS2~g00Q8S30Q30g00QXS31g00R8S32Q!sQ&Q2~Q!sG$Q!sB%\S33!sB:S@S34!u2%SkS35Q10!#Zz$36g00TNS37g00U5S38!sA$AO2S39!t{$UXS3:O7Q!t&9Q!s}$Q39g00V8S3;Q!t'&SO2S3<O4Q3:O7O7g00V_S3=Q3!sg$|!sr8!s=9g00WAS3>!tM9!td@<g00WeS3?Q36!tY'6Q!tT'!sb?g00XLS3@!sm$!v2%!#:V%2S3A!u['QO2S3BO3Q3?Q!sR$g00XoS3C!tL%!s`'9O2O3Q39O3!tS'8Q!v%B!xT9!ueB6Q37Q3A!t3&!sSBAQ!ws,VO2S3D!ws+Q!wnXQ!wiXDQ!wd1S3E!wgH!vz'8!w\+F!wL+Q!wG&D!sK&2j!wG%A!wG~!wG-!tg%6O2S3G!wRIG!wR$!wGeE!{BKYR!tF$9Q!z|0!vV4r!vV%G!vV~!t^%Z5!s-&X!tO$!zT%7O2Q1@!#UH$3S3HO2!v}$F!vrIF!vr$H!vr5!wQD?!|R,O8!s$/g00[;!sc+31O2g00[]f0f2Q1ug00\OS3Ig00\oS3JO2Q1LQ!s6$]Of0f2O2Q3JO3dg00^;!uX$Xf1O3O4i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x!#qU$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$!tk%!s%5!#`D&3O2S3KQ1>f3!#ae'lg00^ZS3L!#_p&!#c3$q!#f<'f8O2f5!#f&-1Q!sk+!#av%YQ!sf'S3M!#j[%6!#j['f9!sh5!t_%4!#a}$4!so'!sc'Q1Nf9!#H#%!sk':O2f6!sk5=!#c2,<!t\%!tM$7f8!sQ'!s+J125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;f0f8f?fFf7fMf>fEf6f=f5fDf4fKfLO>i2<7__arith!xe$<i2=7__sat15!s7$=i2>!s7&4!s7$>!s='?2H0!s2$?i2@2H!sU%@i2A3H1!s?%Ai2B2r1!s2$Bi2C2q!s2%Ci2D3H13!s3$Di2E3H12!s3$Ei2F3H1!sM%F!sk'G2H9!s2$Gi2H2r!t'%Hi2I2q!s2%Ii2J2H8!s2$Ji2K2H7!s2$Ki2L2H6!s2$L!tn'M2H!u@%Mi2N1r!s1$Ni2O1q!s1$Oi2P2H!tj%Pi2Q2H!ti%Qi2R2H!th%R!s+$?i2S1H!s1$S!#}C$Q1K!}d$_7Q1KO1O6Q1Gg00`cf1O1O6O3Q1Lg00bLQ1EO1g00boQ1FO1Q1FO3ei2T2He!|&$Ti2U1!s1%Uo").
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


Lemma rw_cells_bytes_at' : forall segs m A cs, rw_cells segs m A cs -> bytes_at segs m A (cells_bytes cs).
Proof. intros segs m A cs [[_ H] _]. exact H. Qed.

Definition A_FMT_emit : Z := 0x102e5.
Definition A_FMT_usage : Z := 0x102ec.
Definition A_FMT_too_big : Z := 0x10327.
Definition A_FMT_cannot_open : Z := 0x10361.
Definition A_FMT_read_error : Z := 0x1036e.
Definition A_NULLSTR : Z := 0x1070c.
