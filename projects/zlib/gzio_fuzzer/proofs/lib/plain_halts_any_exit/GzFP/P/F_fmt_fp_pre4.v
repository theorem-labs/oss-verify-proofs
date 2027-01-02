(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/F_fmt_fp_pre4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 4 of its 404 lines of code are new or changed and 7 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzFP.Lib Require Import SFModel Arr Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzFP.P Require Import F_memset F_memcpy F_fwritex F_pad F_divtf3_main FmtFp_split FmtFp_splitR FmtFp_splitH F_fmt_fp_lib F_fmt_fp_calls F_fmt_fp_pre F_fmt_fp_pre2 F_fmt_fp_pre3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_F_fmt_fp_pre4 () := KReplay.lz_vm "##KBI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C!ul78eq_ind_r!tq=add!sC=div!sC<6modulo!sc=mul!u0G1!u083iff!x782eq!x6>7div_mo!uI=>pow_pos_nonneg!t184True!t3>:pow!sf&K!tq;1!t$29Datatypes:comparison!u??!sL%eK!sm;4list01I4!sg&9micromega:ZM!s1';!s|%Proof!|#4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op201K!uOA1!v6<8B!t\&C!y#@CZ!sT$Checker_sou!vk?bool00K!sFA1!t@A=!t@0C!y[<4f!xF5!|]%5Fals!}F?=mod!~2$bound!t169SatDivModCZ_mod!}s&!s,&!sWCdiv!sW1!x:I5!|]@3!sD@2!yhE3!sIE5!sIE!t7F7!#:`=N02!#7d76!#9n$!|uF8!sJF5!w7I3!zg<6option!ud8!t;36!#9l8or00!#:G8not!zXAneg!zX&!sM'5!tH$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#8fA!u`7!#8f:3!v}D5Psatz06!sOK2!tl<3nat!sEC1!t5K5!sOK7!v+N2!s{K4!|I>3Pol!#7s-!#D%53!tbN!#:NF3!sJF9!tBN!uUD2!sGC3!#@k<mod_addC:9OSSVerify6!tE$s4zlib;gzio_fuzzer3libDplain_halts_any_exit4GzFP1P=F_fmt_fp_pre45rot10!s~u8!s~$_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Lemma lxor_sign_lt : forall x y, (-2^63 <= x < 2^63)%Z -> (-2^63 <= y < 2^63)%Z ->
  (Z.lxor (Z.land x 18446744073709551615) 9223372036854775808 <? Z.lxor (Z.land y 18446744073709551615) 9223372036854775808) = (x <? y)%Z.
Proof.
  intros x y Hx Hy. rewrite !land_W64. change 9223372036854775808%Z with (2^63)%Z.
  rewrite !zb_lxor_sign by (apply Z.mod_pos_bound; lia).
  destruct (Z.ltb_spec0 x y); [apply Z.ltb_lt | apply Z.ltb_ge]; mlia.
Qed.
Lemma lxor_sign_lt_m4 : forall x, (-2^63 <= x < 2^63)%Z ->
  (Z.lxor (Z.land x 18446744073709551615) 9223372036854775808 <? 9223372036854775804) = (x <? -4)%Z.
Proof. intros x Hx. rewrite <- (lxor_sign_lt x (-4)) by lia. reflexivity. Qed.
Lemma ltb1_eqb0 : forall p, (0 <= p)%Z -> (p <? 1) = (p =? 0)%Z.
Proof. intros p Hp. destruct (Z.ltb_spec0 p 1), (Z.eqb_spec p 0); try reflexivity; lia. Qed.
Lemma lnot_W64 : forall e, Z.lxor (Z.land e 18446744073709551615) 18446744073709551615 = Z.land (- e - 1) 18446744073709551615.
Proof.
  intros e. pose proof (Z.mod_pos_bound e (2^64) ltac:(lia)).
  rewrite zb_lxor_ones by (rewrite land_W64; lia). rewrite !land_W64. mlia.
Qed.

Definition gadj_pp (p : Z) : Z := (p + Z.b2z (p <? 1))%Z.
Definition gadj_c1 (p e : Z) : Z :=
  Z.b2z (Z.lxor (Z.land e 18446744073709551615) 9223372036854775808 <? Z.lxor (Z.land (gadj_pp p) 18446744073709551615) 9223372036854775808)%Z.
Definition gadj_c2 (e : Z) : Z := Z.lxor (Z.b2z (Z.lxor (Z.land e 18446744073709551615) 9223372036854775808 <? 9223372036854775804)%Z) 1.

Lemma gadj_pp_eq : forall p, (0 <= p)%Z -> gadj_pp p = (if p =? 0 then p + 1 else p)%Z.
Proof. intros p Hp. unfold gadj_pp. rewrite ltb1_eqb0 by lia. destruct (p =? 0)%Z; cbn; lia. Qed.
Lemma gadj_c12 : forall p e, (0 <= p < 2^62)%Z -> (-2^62 <= e < 2^62)%Z ->
  Z.land (gadj_c1 p e) (gadj_c2 e) = Z.b2z (gadj_cond p e).
Proof.
  intros p e Hp He. unfold gadj_c1, gadj_c2, gadj_cond. rewrite <- gadj_pp_eq by lia.
  pose proof (gadj_pp_eq p ltac:(lia)) as E. assert (Rpp : (0 <= gadj_pp p < 2^62 + 1)%Z) by (rewrite E; destruct (p =? 0)%Z; lia).
  rewrite lxor_sign_lt, lxor_sign_lt_m4 by lia.
  destruct (Z.ltb_spec0 e (gadj_pp p)), (Z.ltb_spec0 e (-4)), (Z.leb_spec0 (-4) e); try lia; reflexivity.
Qed.
Lemma gadj_t4 : forall t p e, (2 <= t < 2^31)%Z -> (0 <= p < 2^62)%Z -> (-2^62 <= e < 2^62)%Z ->
  bv_swrap 32 (Z.land (t + Z.land (gadj_c1 p e) (gadj_c2 e)) 18446744073709551615 + -2)
  = (if gadj_cond p e then t - 1 else t - 2)%Z.
Proof.
  intros t p e Ht Hp He. rewrite gadj_c12 by lia. rewrite land_W64, swrap32_eq. destruct (gadj_cond p e); cbn [Z.b2z]; mlia.
Qed.
Lemma gadj_s2 : forall p e, (0 <= p < 2^30)%Z -> (-2^30 <= e < 2^30)%Z ->
  bv_swrap 32 (Z.lor (Z.land (Z.land (gadj_c1 p e) (gadj_c2 e) + -1) 18446744073709551615)
                     (Z.lxor (Z.land e 18446744073709551615) 18446744073709551615)
               + Z.land (gadj_pp p) 18446744073709551615)
  = (let p' := (if p =? 0 then p + 1 else p)%Z in if gadj_cond p e then p' - (e + 1) else p' - 1)%Z.
Proof.
  intros p e Hp He. rewrite gadj_c12 by lia. rewrite <- gadj_pp_eq by lia. cbv zeta.
  pose proof (gadj_pp_eq p ltac:(lia)) as E. assert (Rpp : (0 <= gadj_pp p < 2^30 + 1)%Z) by (rewrite E; destruct (p =? 0)%Z; lia).
  rewrite (land_W64_small (gadj_pp p)) by lia. rewrite lnot_W64.
  destruct (gadj_cond p e); cbn [Z.b2z Z.add].
  - change (Z.land 0 18446744073709551615) with 0%Z. rewrite Z.lor_0_l. rewrite land_W64, swrap32_eq. mlia.
  - replace (Z.land (0 + -1) 18446744073709551615) with 18446744073709551615%Z by reflexivity.
    replace (Z.lor 18446744073709551615 (Z.land (- e - 1) 18446744073709551615)) with 18446744073709551615%Z.
    2:{ pose proof (Z.mod_pos_bound (-e-1) (2^64) ltac:(lia)) as Hy. rewrite land_W64.
        set (y := ((- e - 1) mod 2 ^ 64)%Z) in *. clearbody y.
        change 18446744073709551615%Z with (Z.ones 64).
        destruct (Z.eq_dec y 0) as [->|Hne]; [reflexivity|].
        symmetry. rewrite Z.lor_comm. apply Z.lor_ones_low; [lia|]. apply Z.log2_lt_pow2; lia. }
    rewrite swrap32_eq. mlia.
Qed.

Lemma lor32_eq : forall t c, Z.lor t 32 = c -> (t = c \/ t = c - 32)%Z.
Proof.
  intros t c H. pose proof (Z.add_lor_land t 32) as E. rewrite H in E.
  assert (L : Z.land t 32 = (32 * ((t / 32) mod 2))%Z) by (change 32%Z with (2^5)%Z at 1 2; rewrite zb_land_pow2 by lia; reflexivity).
  rewrite L in E. pose proof (Z.mod_pos_bound (t / 32) 2 ltac:(lia)). lia.
Qed.
Lemma andn32_70 : forall t, (0 <= t)%Z -> (Z.land t (-33) = 70 <-> Z.lor t 32 = 102)%Z.
Proof.
  intros t Ht.
  assert (L : Z.land t 32 = (32 * ((t / 32) mod 2))%Z) by (change 32%Z with (2^5)%Z at 1 2; rewrite zb_land_pow2 by lia; reflexivity).
  pose proof (Z.add_lor_land t 32) as E1.
  assert (E2 : Z.land t (-33) = (t - Z.land t 32)%Z).
  { change (-33)%Z with (Z.lnot 32). rewrite <- Z.ldiff_land.
    pose proof (Z.add_lor_land (Z.ldiff t 32) (Z.land t 32)) as E. rewrite Z.lor_ldiff_and in E.
    replace (Z.land (Z.ldiff t 32) (Z.land t 32)) with 0%Z in E; [lia|].
    apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.ldiff_spec, Z.land_spec, Z.bits_0.
    destruct (Z.testbit t n), (Z.testbit 32 n); reflexivity. }
  pose proof (Z.mod_pos_bound (t / 32) 2 ltac:(lia)). rewrite E2. split; intros; lia.
Qed.

Lemma landW_shl1_9 : forall k, Z.land (Z.shiftl (Z.land (4 * k) 18446744073709551615) 1 + k) 18446744073709551615 = Z.land (9 * k) 18446744073709551615.
Proof. intros k. rewrite !land_W64, Z.shiftl_mul_pow2 by lia. change (2^1)%Z with 2%Z. mlia. Qed.
Lemma landW_inner : forall x y, Z.land (Z.land x 18446744073709551615 + y) 18446744073709551615 = Z.land (x + y) 18446744073709551615.
Proof. intros. rewrite !land_W64. mlia. Qed.
Lemma landW_inner_sub : forall x j y, Z.land (Z.land x 18446744073709551615 - j + y) 18446744073709551615 = Z.land (x - j + y) 18446744073709551615.
Proof. intros. rewrite !land_W64. mlia. Qed.
Lemma sgtz_max : forall X, (-2^62 <= X < 2^62)%Z ->
  Z.land (Z.land (0 - Z.b2z (9223372036854775808 <? Z.lxor (Z.land X 18446744073709551615) 9223372036854775808)) 18446744073709551615)
         (Z.land X 18446744073709551615) = Z.max 0 X.
Proof.
  intros X HX. change 9223372036854775808%Z with (2^63)%Z. rewrite (land_W64 X).
  rewrite zb_lxor_sign by (apply Z.mod_pos_bound; lia).
  destruct (Z.ltb_spec0 (2^63) ((X mod 2^64 + 2^63) mod 2^64)) as [H|H]; cbn [Z.b2z Z.sub].
  - change (Z.land (0 - 1) 18446744073709551615) with 18446744073709551615%Z.
    rewrite Z.land_comm, land_W64. mlia.
  - change (Z.land (0 - 0) 18446744073709551615) with 0%Z. rewrite Z.land_0_l. mlia.
Qed.
Lemma land_t_m33 : forall t, (0 <= t < 2^64)%Z -> Z.land t 18446744073709551583 = Z.land t (-33).
Proof.
  intros t Ht. change 18446744073709551583%Z with (Z.land (Z.ones 64) (-33)). rewrite Z.land_assoc.
  rewrite Z.land_ones_low; [reflexivity| lia |]. destruct (Z.eq_dec t 0) as [->|]; [cbn; lia|]. apply Z.log2_lt_pow2; lia.
Qed.

Ltac weq := apply Z_to_bv_eqm; rewrite ?land_W64; rewrite ?Z.shiftl_mul_pow2 by lia; rewrite ?Z.shiftr_div_pow2 by lia;
            change (2^1)%Z with 2%Z; change (2^2)%Z with 4%Z; change (2^3)%Z with 8%Z; mlia.

Definition rot10 (v : Z) : Z :=
  Z.lor (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 (Z.land (v * 18446744072850558157) 18446744073709551615)) 1)) 18446744073709551615)
        (Z.land (bv_swrap 32 (Z.shiftl (Z.land (v * 18446744072850558157) 18446744073709551615) 31)) 18446744073709551615).

Lemma land_small_mul_2p31 : forall a k, (0 <= a < 2^31)%Z -> Z.land a (k * 2^31) = 0%Z.
Proof.
  intros a k Ha. apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.lt_ge_cases n 31).
  - rewrite Z.mul_pow2_bits_low by lia. apply Bool.andb_false_r.
  - rewrite (Z.bits_above_log2 a n); [reflexivity|lia|].
    destruct (Z.eq_dec a 0) as [->|]; [cbn; lia|]. apply (Z.lt_le_trans _ 31); [apply Z.log2_lt_pow2; lia|lia].
Qed.

Lemma rot10_eq : forall v, (0 <= v)%Z ->
  let x32 := ((v * 3435973837) mod 2^32)%Z in
  rot10 v = (x32 / 2 + (x32 mod 2) * (8589934591 * 2^31))%Z.
Proof.
  intros v Hv. cbv zeta. unfold rot10.
  rewrite (land_W64 (v * _)).
  assert (EM : ((v * 18446744072850558157) mod 2 ^ 64) mod 2^32 = ((v * 3435973837) mod 2^32)%Z).
  { rewrite Z.mod_mod_divide by (exists (2^32)%Z; reflexivity).
    rewrite (Z.mul_mod v 18446744072850558157), (Z.mul_mod v 3435973837) by lia.
    replace (18446744072850558157 mod 2 ^ 32)%Z with (3435973837 mod 2 ^ 32)%Z by reflexivity. reflexivity. }
  set (x := ((v * 18446744072850558157) mod 2 ^ 64)%Z) in *.
  assert (Rx : (0 <= x < 2^64)%Z) by (subst x; apply Z.mod_pos_bound; lia).
  set (x32 := ((v * 3435973837) mod 2 ^ 32)%Z) in *.
  assert (Rx32 : (0 <= x32 < 2^32)%Z) by (subst x32; apply Z.mod_pos_bound; lia).
  assert (Ex2 : (x mod 2 = x32 mod 2)%Z).
  { rewrite <- EM. rewrite Z.mod_mod_divide by (exists (2^31)%Z; reflexivity). reflexivity. }
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32)%Z with (2^32)%Z. rewrite EM.
  rewrite (Z.shiftr_div_pow2 x32 1) by lia. change (2^1)%Z with 2%Z.
  replace (bv_swrap 32 (x32 / 2)) with (x32 / 2)%Z by (rewrite swrap32_eq; mlia).
  rewrite (land_W64_small (x32 / 2)) by mlia.
  rewrite Z.shiftl_mul_pow2 by lia.
  replace (Z.land (bv_swrap 32 (x * 2 ^ 31)) 18446744073709551615) with ((x32 mod 2) * (8589934591 * 2^31))%Z.
  2:{ rewrite land_W64, swrap32_eq, <- Ex2. change (2^64)%Z with 18446744073709551616%Z. change (2^31)%Z with 2147483648%Z. mlia. }
  pose proof (Z.add_lor_land (x32 / 2) (x32 mod 2 * (8589934591 * 2 ^ 31))) as E.
  rewrite Z.mul_assoc, land_small_mul_2p31 in E by mlia. rewrite Z.mul_assoc. lia.
Qed.

Lemma rot10_spec : forall v, (0 <= v < 2^32)%Z -> (rot10 v <= 429496729 <-> v mod 10 = 0)%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre4 ()) [] "#',zp%1p%2p%3p%4p%5p%6p'2g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16g002\S17g003:S18g003_S19O1O1S1:Q17Q18!s%1!sB&;O1S1<!s2%=O1S1>O2S1?O2O2S1@g004DS1AQ!tb$4bS1Bg005?S1Cg005\S1Dg006<S1Ef1Q!tN$6YS1F!t0$FQ!s/&!s2q!u/&GO1S1HO1!s$SS1IO1S1J!s4'KO2S1LQ1?O2S1MQ1:O2Q1EQ1DQ!s4/7!tU'!s%}!uN&N!s,%OO1!s$QS1PO1S1QO1S1RO1S1SO1S1TO1S1UQ16Q!xt&OO1!xJ%V!s,%W!xI%7>S1XQ12f0!sL$!vA$YO2g007WS1ZQ10Q1Df2!y_'!wV%!u$&[!s,%\O2S1]Q13O3O2i201zpB0120g0081S1^f1Q1\g008R!tZ$!y~$_Q15Q13!w-$S1`Q12!s4$>O2!s?'?O2pB1!{}$a!s/'b!sN'!s\$cg009:S1dg009V!t&%f1O3pB0000i212Ha!tX$1S1eQ1cQ1d!sf'!t'+pB1!sF$ff1g00::S1gg00:TS1hg00;:S1i!t?'O2Q1`eS1jO1S1kQ1ag00;[S1lg00<;S1mO1g00<gS1nQ!s3&=GS1oQ10!s3%eS1p!s3'>CS1qg00>gS1r!s;'?RS1sg00@1S1tQ1tg00@QS1ug00A1S1vQ!sQ&Q1sQ!sG$Q!sB%US1w!x<%B@S1x!wz$!w[$yg00BcS1zQ!s<&3O2S1{O4g00CJS1|O7O6g00Cj!t%,uO2S1}g00DLf0f2Q!v/$E>S1~g00E^S20O2Q1ZQ!s6$F>f0f2O2Q20O3dg00Fj!t6%f1O3O4S21i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q!z1&\!ye$g00GIS2!wr&f0i257__arith!sU$5i266__sat1!s6$6i27!s6%0!s6$7!s<%O3!s}%f1Q1B!~4$\Q1C!zU$!xE%D!s2&S23O2!tE%fS24f2!zw%HM!s0$O2!yU%!ug$!y_&!s[$5!s4'Df4!s9&6!yw-000g00I>f3!sk/3O2S27Q!sc,Cf5!t_&!s`/Q1_Q1bQ1eQ1fQ!z5$Q1l!yv$Q!y~&Q!yy&Q!yt&Q!y?9Q!y:$Q1{g00IoS28Q1yO4Q1|O7Q1}Q2!v`%2!w\%!wS'5!u[,9f!vr%5!vr%!v~/i28!w<%!sd%8i29!s6%!sn%9O3Q11!u]']!~A&]!wD+C!v7+0Q26!ts$A!s+$!wr&f1O2f0O2S2:!s=$@Q1X!st$WQ1YO2S2;!xM&2!yK$S2<O2i2:2Hv!~<$:i2;1v!~g$;!tV,2:!tV%2:!~l$O2!w/70!s%$!w51g00JVS2=!}#%K4S2>!tJ$O2f!wQ+O4!wSHg00KRS2?!uo$?!s7%L5S2@!tE$!}h%:O2S2Ag00LXS2B!s9$9O2S2CO3S2DQ!sR%!s?&!#7@%2S2E!se'KO2S2FO3O3!sQ'!t'/7Q1<O1S2GO2S2HQ2C!{b$M;!sO$Ag00M^Q1=O1O3S2I!sk$1z!sn'?!st-y!sa$Q2EO3Q!t<$!ynAi2<4__x1!wZ$<i2=4__x2!s4$=!w;'!~e%B!xs':f0O2Q1L!#=+%EQ2G!s8%!x&&E!yD,0O2f1O2!ur$O3!xq$<!s+$=f0f5f!}P$!{-9!tD62!tD42!tD92!tD0g00N<!sr33!sY$f!sJ%S2JO2S2K!t#,!~o$!#?v$O2S2M!se$!{O%BQ1CQ1Df0!#@<$2N!#@<-!s4+V!tc%YO!#7F$0f3!{v&OO!v{%!|g+DQ2K!sq$!t22f0!t#-!s3+!s~-!sq/!|=8!#4I1!|&%!zQ$PQ!#;D+NXS2Q!#:l9O<S2R!|B9!#5-CO`S2SQ2C!z>&S2T!s[A2CQ!#5^-O7g00PGS2UQ1t!tw$PiS2V!t[U2CQ1zQ1{!{n'!sj^!}_+!~8&W!sze2A!tfo!#F?'2XO2S2Y!t&o;O1S2ZO2S2[!s}o[O1S2\O2S2]!s}oGO1S2^O2S2_!s}oNO1S2`O2S2a!xjfH!#7B'!xSR;!xS%bO2S2c!|?+!s$48!#8C:!#8;$!sw$1Q14Q15f!#E}$O2g00QMS2d!#C++3O3Q!s6/!{f&!s;1:!s612X!s62Z!s62\!s62^!s62`!s62G!#Df,2bO3O2!s$3!#Jb,<f0f6f8!#9S=2dQ2<!t/,2!uL72!uL22!uL22!uL22!uL22!uL22!uL22!uL/2!uL:!tx$O!s[,3!tx73!tx23!tx23!tx23!tx23!tx23!tx23!tx/3!tx8!#;d1!#<W+5!#<W$4!#<{$2!#XS6!s%e=O1!s$QS2eO1S2fO1S2g!s7%hO2S2i!#=c/!s4-UQ17Q2gO1S2jO2S2kO!#=v14!#=v%lO2f0Q2l!#=u&3!|t'!#H@$!#@1&7!#Gm&mO!#Fy$m!#@W'!sR&!#=@$nQ15!#M3'S2o!w-<9O2S2pQ2JO2Q!uB%q!uB0!s4&!u//!#Hj$>2Rs!|D$>!#Hp&?1spB012?!u-66O2S2r!#Qs$2s!u2&s!#A_'t!sY-3O2Q29O2Q1^!tx08!tc&3!#BZ%u!u$&!to$g00QgS2v!vt%Q1:!vu&wO1S2x!s<'!st$2pQ!sb+S2y!t/+Q1CQ2y!#U}'D!s3,O3!#O-%24!s;'Q1`!u%-D!tw0:O2S2z!t3/{!#Iz%|!uo&|!t#&!#Pg'R@S2}Q!sN&Q15!u7&2S2~!t5$!s7%!t51;O2S30!t5-31!t5%3!#R:%32!sj$!t5/gS33Q!sN&Q2w!v6'!y%1<O2S34!t#/5!tf&3!v$'g00SMS36Q!sA'!sr,!ts1=O2S37!sr/8!sW%38!vt+1CQ!s<'!sg5>O2S39Q!x\1!sN$^!sK,?O2S3:!sK-!xw+2h!xw%3;O1S3<!ts'!s_'@O2S3=!s_$S3>!s>&2h!ta$>!sq$!xy%!s3+!xy/!s;&!#Sh%!uT%?!y+1!t6'AO2S3@!t6&A!sR&B!sb%3B!t&&!t$'}Q!sI&!yB$!u7$2S3C!xw&2h!t$0BO2S3D!t$&E!t$&F!xo&F!xo0Q33Q!sI&Q3;!xj-!sr'CO2S3G!sr&H!tQ&!xb+Q36Q!s<'!se,!tY-DO2S3I!se&J!sO&J!xU0!s<&!s_2EO2S3K!xR/0f5Q1gQ1hQ!#`J$!wP&3?eO1S3L!#?e-!sA%S3Mf=Q1jO1S3N!#5b+8!vc$f!yt%O2S3O!#Lb4p-0p-!#Qg$!s%,g00T3S3PQ1mg00TSS3Qg00U?S3R!sD%UhS3S!s1%VQS3TQ!s%4g00W0S3UO1O1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O2S3\Q!ss$Q3ZO2S3]O3S3^Q3QQ!t<'WOS3_!s1%X8S3`!ts$\O2!s]'UO2S3aO3!s6'XO2S3bO3!sj+!s?'TQ3[O1S3cO2S3dQ3^!sJ&!sD%YO2S3eg00XaS3f!s`'_!s+$!tB$2j!tB,VO2S3gO3!sM6!#k8~!#k8&8Q1SO1!s$_S3h!s1&2S3i!v@-U!s9%jO3S3k!uU'a!wS+YMS3l!s1%Z6S3m!s1&WS3n!#?fQ!s%ST!uGA!s$CS3o!uP%p!uc-TQ3cO1S3qO1S3rO2S3s!xB,l!s+$pQ3dO3Q3bO3!s$'g00[5S3tO!#CP,!#V6$O3!#V8+=!yJ$!s+%>Q10f4O2f2!#_H+f1!sD05O2f3!sD,O4S3u!#_k'!#Vk8Q!#Vf8g00[aS3!#M57f7O6S3w!#MSA!#_t$;O2S3xQ28!#M^%!#6]$!#Vj+Q!#Ve%!tl<!s=91q!#ObT3y!#W6/O6S3z!tM+!uBA!#`u,2A!uQ'!#UJ%2S3{O3S3|!#a>&{!#a4$!#a]$!s`-3y!s`'[O2O3Q3xO3S3}!t]'8!v%D!#[W8!wj:8O6S3~!uNBEQ28!#XX+!wT~!wT52A!wT0S40O6!wTI3x!vx-DQ2E!#eA'O8S41!veZ!tA@1{Q2S!#fl2!xe$42Q1!s-$3!#VQG43!w8$I!w84g00\ES44!vgV!td%C!z^'E!#iT0UO2!}1'jO2!#4&$Q2S!sE'YO2!wH+5!u{D!|N07O8!s$'!#X=@!#iJ$i2@4__x3!s4$@i2A4__x!sH%Ai2B4__x5!s4$Bi2C4__p!#j8$Ci2D4__p!#eH$D!#?R7Q11f5Q15f!#@v+;Q!#v/&S46!#F324O2S4!#Gz%!#F0&f6O2f5O2S4!#G~,1f8!s}%!#LB%2w!s}+!#Q4%7Q1BQ47f5!#FX+S49Q2t!#P>'f5Q1Ef6!#Og-S4:!ta'!#hl$!#uD0!s+8!#l-'!s+$@!s+$A!s+$B!s+$C!s+$Df0!#C?%=O!#vb&6O2f7f6fLf=f>f5f<f4fCfEO<!#ZC$i2E7!#y4$!#u1$Ei2F!#tg$9!s6$F!s<'G2H!sH%Gi2H2H!#Z|$Hi2I2r!s>%Ii2J2q!xu%Ji2K2H8!s2$Ki2L2H!#[H$Li2M2H!#[Z$M!sh'N2H4!s2$Ni2O1r!s1$Oi2P2q!t#%Pi2Q2H!yj%Qi2R2H!y|%Ri2S2H!t?%S!ti'T1H!s1$T!yG$>!s+$:f5f0f4f7O8!s6$Tf0O1!#Y]+4!#Zz64Q!#Zz04!#Zz14!#Zz14!#Zz14!#Zz14!#Zz14!#Zz-4!#Zz8!sS+5!tp75!tp25!tp25!tp25!tp25!tp25!tp25!tp/5!tp6!#Xb;7O2!{[%!#\j%2hO2S4;!#Q1%EQ1DQ!s4'!#Zo46!{y&f0!s7,!us+!#Z{%!s6%!~Y%!#Xx29!#[$%4<!#Og$4<!#[$&!#Zd730!#ZZ,4=!tr0=!tr52<!}c$!#ZT'!#ZO;8O!#cc+2S4!$1K%4>!#\]2!sK,Q1!xU+!#~U'!#Z`&2z!s}$!sD'KO2S4?!#U$/!#ZC130Q!sG+S4@!wb+Q1CQ4@!#5#&1D!s3,!#TH-!s;&!#ZC834!t%/A!sP$S4!#T;%4B!su&!#T;+!sI&Q!#Z%737!ss/C!ss&DO2Q12Q4D!#T-3!sI&!#Yr539!sp/E!u7&!#T+/!s<'!#Yc43:!sc/F!sM%4F!#T&-!s<'!s]0=Q!wM21!#YO&3@!sA-!#Y/-3D!s?$S4GQ!#X}-4G!#:[&1D!s3,!w[0!s;%Q!#Xr43G!sy&!#V\$S4I!wS&I!sm&!wS-!#W#&!#X]33I!sk&!#Vb$S4K!wK&K!wK5!#WC&!#XS03K!sh&L!v/&!wC1L!s[3!#38,FO2S4M!se&N!sO%4N!wE0!s<&!s_2GO2S4O!wL/0Q3LQ3MQ3NQ!#WTKQ3PQ1m!#UC,!#Nv$m!s+$n!}{+P!#O]&WO2S4Q!#OM+g!sX&4PQ3j!#BC%!ss,e!sD-b!sB%!#Ur'!#R}2!#U]2!#Q$%4RQ3e!#V%14RQ!tR%g!#Pc&Q!#P^&!#PZ+S4S!#P]'!#OsZ!#GCF3x!#G#&3wO7S4T!#JjY!#NRP!#N4'2W!#N4,!#Mkd!#J+FE!ug+~O7S4U!t9C!#Ka,!#I^9!#HPB2W!#HP9!#HNF!#HF$!#H>$!#H6$!#H-$!#G~@Q27!#G<$VQ!#Gn-4!#7\%!#GS/Q27f8O2S4WQ49!#F~+4Q1Ef5!#F~0X!sq'!#:o&!#G'B!#F}M5f!#=M$S4YQ15f6!#4|%Zf7f6fN!#G'-O;!vE$!#FH$E!s+$F!s2-G!s+$!#D|$I!s+$J!s+$K!s+$L!s+$M!sJ-N!s+$O!s+$P!s+$Q!s+$R!s+$S!sz-!#Er07f0f6f9!#Er86Q!#Ck06!#Ck16!#Ck16!#Ck16!#Ck16!#Ck16!#Ck-6!#Ck6!sQ+7!tY27!tY27!tY27!tY27!tY27!tY27!tY/7!tY4!#CB52pQ1Ef8!#E=0[!#<w%!#CI$!s4&!#E=48!#E=28!uU%!#E8%!$A\$!#C\3;!#E3&\!#<P%\!#E3@7!#E3-]!th0]!th5!#E3K!sm$!{J$^!tV&^!#E--c!#BD&!#Dt134!#D3&KO2S4_O!#Do>7Q!sG+S4`Q!#Do/`!sY$O!#@:$!s3'!#@:/!s;%!#Do99!t%/a!u@&b!u@&b!su&!#@B,!sI%!#Do9:!ss/c!ss&dO!#@J$d!#@J4!sI%!#Do6=!sp/e!u7&!#@R0e!sc3!tU+@!sc/f!sM%4f!#@P/!s<&!s]0DQ!wM21!#Do'G!sA-!#Do/I!s?$S4gQ!#Do/g!sQ$!w[&!s3'!w[0!s;%!#Do6K!sy&h!u7&i!wS&i!sm&!wS-!sI%!#Do54M!sk&j!sk&k!wK&k!wK5!sI%!#Do24O!sh&l!v/&!wC1l!s[3!#D6,HO2S4m!se&n!sO%4n!wE0!s<&!s_2IO2S4o!wL/!#Do\g00\iS4pg00]US4q!sB$;g00^6S4rQ!#E%'17Q2fO1S4sO2Q19!#E?,FQ!$_B%2O4!#Dr%gQ!#sP7!{N%tQ3aO3S4u!#sr6!vK$jO3S4v!sE'd!#Ea,\!#De1Q3QQ4Q!t<,!s{+!se,\!t51iQ3]!#Ek+e!#En&t!#Ei,!#Em-3!#oI5!#EjD!#Dy~!#Dy7A!#DyX!#D0O!#hky42Q2AO3S4w!#h]Hw!#h]9!#Ex=40!#fxR!#EPV!#EF5_!#EF0!#E<%!#;a,2r!{{&x!#4k%x!#;Z'XQ4:Q2w!#e>o4YQ!#E'%P!#e08!s+$!#E,~!#E,@9f0f8f;!#E,88!#CB18!#CB18!#CB18!#CB18!#CB18!#CB-8!#CB4!sO+9!tG29!tG29!tG29!tG29!tG29!tG/9!tG2!#`}81Ef:!#Da0!$9I&!#Bw$!s4&!#Da4:!#Da2:!uC%!#Da$2X!zk$!#C23=!#Da&z!zU&z!#Da@:!#Da-{!th0{!th5!#DaK<O2Q2XO2S4!$;K%4|!#bi32X!sA%2X!#Di49Q1E!s?$KO2S4}O!#Di>:Q!sG+S4~Q!#Di/~!#Ce%!uG$!s3'!#@4/!s;%!#Di9=!t%-5!#;L%5!#dk%5!$<F$!#@<-!sI&!#Di9@!ss/!#Gx%53O2Q12Q53!#@D3!sI&!#Di6D!sp/4!u7&!#@L/!s<'!#Di5G!sc/!$=f%55!#@J-!s<'!s]0IQ!wM21!#Di'K!sA-!#Di-4M!s?$S56Q!#Di-5!#S'$!w[%!s3+!w[/!s;&!#Di54O!sy&7!u7&!$8A$Q58!sm&!wS-!sI%!#Di6m!sk&9!sk&:!wK&:!wK5!sI%!#Di3o!sh&;!v/&!wC1;!s[3!#D0,JO2S5<!se&=!sO%5=!wE0!s<&!s_2KO2S5>!wL/!#DiW!#`0O!#AD~!#AD7Y!#AD~!#AD%!#^NZY!#^N~!#^N5!#?|5}!#?|7XQ!#]y'2X!#]tn!#?[+R!#]`~!#]`Y;f0f:f=!#?Y8:!#>$1:!#>$1:!#>$1:!#>$1:!#>$-:!#>$2!sM+;!t52;!t52;!t52;!t52;!t5/;!t50!#[#81Ef<!#?5/5?!#=K-!s4'!#?54<!#?52<!u1%!#?5%!y|%!#=^3?!#?5%5@!#6f%@!#?5@@!#?5,5A!th0A!th5!#?5K>O2Q2ZO2S5!#xG%5B!#?54Z!sA%2Z!#?54=Q1E!s?$KO2S5CO!#?5>@Q!sG+S5!#6~+Q1CQ5D!#>1%!uG$!s3'!#:X/!s;%!#?59D!t%/!#xl$S5F!uH&!#x?$!#:`/!#y7&!#?57G!ss/G!ss&HO!#:h$H!#:h4G!#>P2!w{+I!sp/I!u7&!#:p0I!sc3!tU+K!sc/J!sM%5!$Om/!s<'!s]/4MQ!wM21!#?5&4O!sA-!#?5/m!s?$S5KQ!#?5/K!sQ$!w[&!s3'!w[0!s;%!#?56o!sy&!#x|$S5M!wS&M!sm&!wS-!#yG&!#?535<!sk&!#y&$S5O!wK&O!wK5!#yM%!#?515>!sh&P!v/&!wC1P!s[3!#>T,LO2S5Q!se&R!sO%5R!wE0!s<&!s_2MO2S5S!wL/!#ziag!#yz+!#[g7!$P4%8Q!$NF,5T!#Zr/!#\=-XO2!#y{45TQ!$RF$!#[A'j!#[?-QQ3a!s+$b!#{V,!tQ28Q1QO1S5!$O\$5V!#]i$5W!sU:RO1S5XO2S5YQ!$MA$!#}C1R!sn%Z!#}C&qO2S5[!t`04pQ!#`+&Q!#`#2e!$0Z$!#_|18!s%p!%ApU!s$&!#aN+d!#aN,a!vy=R!s]%!w^$!#_~%!#`~'!#b664sO2!wH$!sB04t!xU&!s:%!w81!yU$2S5\!$R40rO1S5]!u&$!$WJ9!s_%!s\&5]O2S5^!x?+5\!xM$!#a{0!#rp1!#b,~!#b,j[!#b,~!#b,~!#b,$[O3S5_!#b,G5_!#b,T!viA[!$JQ_!#IYh5C!#bWE!#AA$`!#:J%`!#bW0!st%2ZQ!$Hzs!#J,+T!#bb~!#bb[=f0f<f?!#J/8<!#Hh1<!#Hh1<!#Hh1<!#Hh-<!#Hh0!sK+=!s{2=!s{2=!s{2=!s{/=!s{-!#`%81Ef>!#Ic0a!#Gy/a!#Gy4!t%%>!#Ic2>!tw%!#Ic%\!z-$!#H43A!#Ic&!#{c%5b!#Ic@G!#Ic-c!th0c!th5!#IcK@O2Q2\O2S5d!tV&d!#Ic4!$%H%2\!#Ic4DQ1E!s?$KO2S5eO!#Ic>GQ!sG+S5fQ!#Ic/!#|/$O!#E-$!s3'!#E-/!#|Q&!#Ic7I!t%/g!#Hn%h!uH&h!su&!#E6,!sI%!#Ic9K!ss/!%#W$S5jO!#E>$j!#E>4i!#H~2!w{'4M!sp/k!u7&!#EF0k!sc3!#I+'O!sc/l!sM%5l!#ED/!s<&!s]0mQ!wM21!#Ic'o!sA-!#Ic-5<!s?$S5mQ!#Ic/m!sQ$!w[&!s3'!w[0!s;%!#Ic55>!sy&!#}1$S5o!wS&o!sm&!wS-!#}T%!#Ic5Q!sk&p!sk&q!wK&q!wK5!sI%!#Ic3S!sh&r!v/&!wC1r!s[3!#I&,NO2S5s!se&t!sO%5t!wE0!s<&!s_2OO2S5u!wL/!#ar~!#ar~!#ar=]!#ar~!#ara]!#ar~!#arG!xj$!#ar@\!#arxV!#ar~!#arY?f0f>fA!#>i8>!#=\1>!#=\1>!#=\->!#=\-!sI+?!si2?!si2?!si/?!si+!#_981Ef@!#>E0v!#<[/v!#<[4!t#%@!#>E2@!te%!#>E%^!y4$!#<n3C!#>E&w!#5v%w!#>E@K!#>E-x!th0x!th5!#>EKBO2Q2^O2S5y!tV&y!#>E4!$?7%2^!#>E4IQ1E!s?$KO2S5zO!#>E>KQ!sG+S5{Q!#>E/!#{M$O!#9h$!s3'!#9h/!#{}&!#>E64M!t%/!%7p$S5}!uH&}!su&!#9p,!sI%!#>E84O!ss/!#zX$S60O2Q12Q60!#9x4~!#=`2!#>E'm!sp-6!%80%!#:$06!%8F3!tU+o!sc/!vq&62!#9~-6!#>#,!s]'5<Q!wM21!#>E&5>!sA-!#>E/Q!s?$S6!y/'!#>E$6!$pJ'1D!s3,!w[/!s;&!#>E6S!sy&4!u7&5!wS%65!sm&!wS,!sI&!#>E6s!sk&!$No%67!wK&7!wK4!sI&!#>E3u!sh&!#zX$!wC38!s[3!#=d,PO2S69!se&:!sO%6:!wE0!s<&!s_2QO2S6;!wL/!#a&l!#_$;F!s%~1!#^js!s%/!t1/P!#^jC!s$JS6<!sKE!s$@2S6=!$@Y2!w@-6=!#dR-5V!#dRE!#f-+s!$BP+!#cK1!$C]87Q18Q5U!tf%!#`W7!$bW-!#`W0!v#$2S6>Q!#_n$!t+7!sJ%!#eP-6>!th+!#b<,O!#`5~!#`5u_!#`5~!#`5~!#`5$_O3S6?!#`5G6?!#`5r_!#`5~!#`5Jz!#`5F^O2S6!#|$%6@!#`57^!#`5~X!#`5~!#`5[Af0f@fC!#HJ8@!#GO1@!#GO-@!#GO+!sG+A!sW2A!sW/A!sW&!#]T81EfB!#G~/6!$$@/6!$$@5!s}%B!#G~2B!tS%!#G~%!#4k$!#FO3E!#G~%6!$$R%6B!#G~?4O!#G~,6C!th0C!th5!#G~KDO2Q2`O2S6D!tV&D!#G~4!#h&%2`!#G~34MQ1E!s?$KO2S6EO!#G~=4OQ!sG+S6FQ!#G~-6!$$~&!uG$!s3'!#CI/!$za&!#G~7m!t%/!$%5%6H!uH&H!su&!#CQ,!$%5&!#G~7o!ss/!$$z$S6JO!#CY$J!#CY4!$%E3!w{'5<!sp/K!u7&!#Ca0K!sc3!#GG'>!sc/L!sM%6L!#C_/!s<&!s]0QQ!wM21!#G~'S!sA-!#G~/s!s?$S6MQ!#G~/!$%-&!w[$!s3'!w[0!s;%!#G~6u!sy&!$%=%6O!wS&O!sm&!wS-!$%=&!#G~369!sk&!$%&$S6Q!wK&Q!wK5!$%M3C!sh$;!sh&!$%,&!wC1R!s[3!#GE,RO2S6!vP%S6T!sO%6T!wE0!s<&!s_2SO2S6U!wL/!#_E~!#_E~!#_E=a!#_E~!#_Eaa!#_E~!#_EG!xj$!#_E@`!#_ExZ!#_E~!#_EYCf0fBfE!#=y8B!#=8-B!#=8&!sE+C!sE/C!sE$!#\d81EfD!#=U0V!#;k/V!#;k4!s{%D!#=U2D!tA&!#=U$G!xD$!#;~3G!#=U&W!#5-%W!#=U@o!#=U-X!th0X!th5!#=U8S6Y!tX6FO2S6ZQ2GO2S6[!t\&[!#=[4G!sA%2G!#=[4mQ1E!s?$KO2S6\O!#=[>oQ!sG+S6]Q!#=[/!$xe$O!#8~$!s3'!#8~/!$y=&!#=[65<!t%/^!#<f%_!uH&_!su&!#9-,!sI%!#=[85>!ss/!$wx$S6aO!#96$a!#964`!#<v2!#=['Q!sp/!$x0$!#9>2b!sc3!tU+S!sc/!#{N%6c!#9</!#{r&!s]/sQ!wM21!#=['u!sA-!#=[-69!s?$S6dQ!#=[/d!sQ$!w[&!s3'!w[0!s;%!#=[56;!sy&e!u7&f!wS&f!sm&!wS-!sI%!#=[6!uy%S6!$wh$S6h!wK&h!wK5!$x3&!#=[1U!sh&!$wx$!wC3i!s[3!#<z,TO2S6j!se&k!sO%6k!wE0!s<&!s_2UO2S6l!wL/!$@_{5YQ3\!$91+ZQ3]!#Yb/!$>/:5XO!$>&7!#]<'I!#[o0!$<l'e!$<l;5Y!$<Z7QQ3]!$vZ?s!#ZN0iQ5[!#Zb+d!$<v,e!#ZJ+!#ZL+!$-t'!#ZJ~!#ZJjH!#ZJ~!#ZJ~!#ZJ$HO3S6m!#ZJHm!#ZJrH!#ZJ~!#ZJI!~0$!#ZJCGO2S6n!#5D%n!#ZJ7G!#ZJ~\!#ZJ~!#ZJ[Ef0fDfG!#CO/!#Aj'b!#Aj+bQ!#@816ZQ2bO2S6!$03%6o!#@-4!$8u%2b!#@-:b!#@-%p!#@-B!sG'S6qQ!#@-/q!#@--q!#@-6q!#@-A!t%,!$}G%6!&3V%6s!#@-4r!#@-A!ss,t!ss&u!#;a%u!#;a4t!#@->!sp,v!#@-7v!#@->!sc,w!#@-%w!#;g/w!#@-8p!#@-<p!#@-:pO2S6xQ!#@-/x!sQ$!w[&!s3'!w[0!s;%!#@-9!sy$y!u7&!$zE%6z!sm&!wS-!sI%!#@-9!sk${!sk&|!wK&|!wK5!sI%!#@-6!sh$}!v/&!wC1}!s[3!tE%j!s[&~!sE%6~!w;0!s<&!sU,l!w8/!#VO~!#VO~!#VO=c!#VO~!#VOac!#VO~!#VOHp!#VOCb!#VOx\!#VO~!#VOY!#9~5n2001000010211000!s'$!sF~!sF51!sF~!sFZi2U2Hs!v`$UQ1DQ2MQ1?O2g00^WQ2KQ2LQ1?!&m8V!&%+VI!|T16!&mL<!{_%?!{7$!%yl'!&mU<O4O6Q1!&dz,3O2!&e=$KO2f0O6!yY-:f5f3f4O!sa%?i2V1q!s1$V!s+$>i2W2Ev!s2$WQ1XQ!&m2&Q2!%zM&eg00_8f1O1g00`Pf1!#6~7!u8$!&cS2P!%bbY2T!&-i:3O6!&-9-T!#4BGC!tn'1Q14f1O2Q2n!#3&3C!%\>$5!yG$f5f4O3!wF<2O6!v{%!s+$;o").
Qed.

Lemma remuw_small : forall v i, (0 <= v < 2^31)%Z -> (0 < i < 2^31)%Z ->
  v_remuw (Z_to_bv 64 v) (Z_to_bv 64 i) = Z_to_bv 64 (v mod i)%Z.
Proof.
  intros v i Hv Hi. unfold v_remuw. rewrite !unsigned_lit by lia.
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32)%Z with 4294967296%Z.
  rewrite (Z.mod_small i 4294967296), (Z.mod_small v 4294967296) by lia. destruct (Z.eqb_spec i 0); [lia|].
  f_equal. rewrite swrap32_eq. pose proof (Z.mod_pos_bound v i ltac:(lia)).
  rewrite (Z.mod_small (v mod i + 2147483648) 4294967296) by lia. lia.
Qed.
Lemma pow10_le_v : forall n v, (0 <= n)%Z -> (10 ^ n <= v)%Z -> (v < 1000000000)%Z -> (n <= 8)%Z.
Proof.
  intros n v Hn Hle Hv. destruct (Z.le_gt_cases n 8); [assumption|].
  assert (10 ^ 9 <= 10 ^ n)%Z by (apply Z.pow_le_mono_r; lia). change (10^9)%Z with 1000000000%Z in H0. lia.
Qed.
Lemma rot10_range : forall v, (0 <= v)%Z -> (0 <= rot10 v < 2^64)%Z.
Proof.
  intros v Hv. rewrite rot10_eq by lia. cbv zeta.
  pose proof (Z.mod_pos_bound (v * 3435973837) (2^32) ltac:(lia)). mlia.
Qed.

Lemma div10_magic : forall x, (0 <= x < 2^64)%Z ->
  Z.shiftr (Z.shiftr (x * 14757395258967641293) 64) 3 = (x / 10)%Z.
Proof.
  intros x Hx. rewrite !Z.shiftr_div_pow2 by lia. rewrite Z.div_div by lia. change (2^64 * 2^3)%Z with (2^67)%Z.
  pose proof (Z.div_mod x 10 ltac:(lia)) as E. pose proof (Z.mod_pos_bound x 10 ltac:(lia)) as R.
  pose proof (Z.div_pos x 10 ltac:(lia) ltac:(lia)) as Q0. pose proof (Z.div_lt_upper_bound x 10 (2^64) ltac:(lia) ltac:(lia)) as Q1.
  set (q := (x / 10)%Z) in *. set (s := (x mod 10)%Z) in *. clearbody q s. subst x.
  symmetry. apply (Z.div_unique_pos _ _ _ (2 * q + s * 14757395258967641293)%Z).
  - change (2^67)%Z with 147573952589676412928%Z. change (2^64)%Z with 18446744073709551616%Z in Q1. lia.
  - change (2^67)%Z with 147573952589676412928%Z. lia.
Qed.

Lemma palt_eq : forall p2 a8 fl, (0 <= p2)%Z -> (0 <= a8)%Z -> (a8 = 0%Z <-> Z.land fl 8 = 0%Z) ->
  (if negb (p2 =? 0)%Z || negb (Z.land fl 8 =? 0)%Z then 1%Z else 0%Z) = Z.b2z (0 <? Z.lor p2 a8)%Z.
Proof.
  intros p2 a8 fl Hp Ha [H1 H2].
  pose proof (Z.lor_nonneg p2 a8) as N. pose proof (Z.lor_eq_0_iff p2 a8) as [E1 E2].
  destruct (Z.eqb_spec p2 0) as [Hp0|Hp0]; destruct (Z.eqb_spec (Z.land fl 8) 0) as [Hf|Hf]; destruct (Z.ltb_spec0 0 (Z.lor p2 a8)) as [L|L]; cbn; try reflexivity; exfalso.
  - pose proof (H2 Hf). rewrite E2 in L by lia. lia.
  - assert (Z.lor p2 a8 = 0%Z) by lia. destruct (E1 H). pose proof (H1 H3). congruence.
  - assert (Z.lor p2 a8 = 0%Z) by lia. destruct (E1 H). lia.
  - assert (Z.lor p2 a8 = 0%Z) by lia. destruct (E1 H). lia.
Qed.

Lemma abs32_trick : forall e, (-2^31 < e < 2^31)%Z ->
  bv_swrap 32 (Z.lxor (Z.land e 18446744073709551615)
                      (Z.land (bv_swrap 32 (Z.shiftr (bv_swrap 32 (Z.land e 18446744073709551615)) 31)) 18446744073709551615)
               - Z.land (bv_swrap 32 (Z.shiftr (bv_swrap 32 (Z.land e 18446744073709551615)) 31)) 18446744073709551615)
  = Z.abs e.
Proof.
  intros e He. rewrite (land_W64 e).
  assert (E1 : bv_swrap 32 (e mod 2 ^ 64) = e).
  { rewrite swrap32_eq. change (2^64)%Z with 18446744073709551616%Z. mlia. }
  rewrite E1. rewrite Z.shiftr_div_pow2 by lia. change (2^31)%Z with 2147483648%Z.
  destruct (Z.lt_ge_cases e 0) as [Hn|Hp].
  - replace (e / 2147483648)%Z with (-1)%Z by mlia. change (bv_swrap 32 (-1)) with (-1)%Z.
    change (Z.land (-1) 18446744073709551615) with 18446744073709551615%Z.
    rewrite zb_lxor_ones by mlia. rewrite swrap32_eq. mlia.
  - replace (e / 2147483648)%Z with 0%Z by mlia. change (bv_swrap 32 0) with 0%Z.
    change (Z.land 0 18446744073709551615) with 0%Z. rewrite Z.lxor_0_r. rewrite swrap32_eq. mlia.
Qed.

Definition K_set12 (K : midK) (eb : list byte) : midK :=
  MidK (K_pad K) (K_jk40 K) (K_jk8 K) (K_jk3 K) eb (K_jk37 K) (K_p1 K) (K_prefix K) (K_pl K) (K_plz K) (K_pfx K) (K_Ft K).
Lemma lor48_digit : forall d, (0 <= d < 10)%Z -> Z.lor d 48 = (48 + d)%Z.
Proof.
  intros d Hd.
  assert (H : (d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/ d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9)%Z) by lia.
  destruct H as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]; reflexivity.
Qed.
Lemma le1_small : forall v, (0 <= v < 256)%Z -> le1 (Z_to_bv 64 v) = [Z_to_bv 8 v].
Proof.
  intros v Hv. unfold le1. rewrite unsigned_lit by lia. cbn [Z_to_le_bytes]. reflexivity.
Qed.
Inductive lboxed : list Z -> list Z -> Prop := LBoxed : forall a, lboxed a a.
Lemma lboxed_intro : forall b : list Z, exists a, lboxed a b.
Proof. intros b. exists b. constructor. Qed.
Lemma rw_cells_CB_length : forall m A n (bs : list byte) rest, rw_cells psegs m A (CB n bs :: rest) -> length bs = n.
Proof. intros m A n bs rest [[Hwf _] _]. cbn in Hwf. destruct Hwf as [H _]. exact H. Qed.
Lemma sign_trick : forall e, (-2^62 <= e < 2^62)%Z ->
  (Z.land (Z.shiftr (Z.land e 18446744073709551615) 62) 2 + 43)%Z = (if e <? 0 then 45 else 43)%Z.
Proof.
  intros e He. rewrite land_W64, Z.shiftr_div_pow2 by lia.
  destruct (Z.ltb_spec0 e 0).
  - replace (e mod 2 ^ 64 / 2 ^ 62)%Z with 3%Z by mlia. reflexivity.
  - replace (e mod 2 ^ 64 / 2 ^ 62)%Z with 0%Z by mlia. reflexivity.
Qed.
Lemma u8_small : forall t, (0 <= t < 256)%Z -> u8 t = t.
Proof. intros t Ht. unfold u8. apply Z.mod_small. lia. Qed.

Lemma bytes_at_slice : forall m a (bs : list byte) i n, bytes_at psegs m a bs -> (i + n <= length bs)%nat ->
  bytes_at psegs m (a + Z.of_nat i) (firstn n (skipn i bs)).
Proof.
  intros m a bs i n H Hin.
  rewrite <- (firstn_skipn i bs) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite firstn_length_le in H by lia.
  rewrite <- (firstn_skipn n (skipn i bs)) in H. apply bytes_at_app in H. destruct H as [H _]. exact H.
Qed.
Lemma zb_zsub : forall l i n, (0 <= i)%Z -> (0 <= n)%Z -> zb (zsub l i n) = firstn (Z.to_nat n) (skipn (Z.to_nat i) (zb l)).
Proof. intros. unfold zb, zsub. rewrite <- firstn_map, <- skipn_map. reflexivity. Qed.
Lemma zb_length : forall l, length (zb l) = length l.
Proof. intros. unfold zb. apply map_length. Qed.
Lemma zb_app : forall l1 l2, zb (l1 ++ l2) = zb l1 ++ zb l2.
Proof. intros. unfold zb. apply map_app. Qed.
Lemma zsub_length : forall l i n, (0 <= i)%Z -> (0 <= n)%Z -> (Z.to_nat i + Z.to_nat n <= length l)%nat -> length (zsub l i n) = Z.to_nat n.
Proof. intros. unfold zsub. rewrite firstn_length_le; [reflexivity|]. rewrite skipn_length. lia. Qed.
Lemma pad_id : forall o c w l fl, (w <= l)%Z -> pad o c w l fl = Some o.
Proof.
  intros. unfold pad. rewrite (proj2 (Z.leb_le w l)) by lia. rewrite Bool.orb_true_r. reflexivity.
Qed.
Lemma land_le_r : forall a b, (0 <= a)%Z -> (0 <= b)%Z -> (Z.land a b <= b)%Z.
Proof.
  intros a b Ha Hb.
  assert (E : Z.ldiff (Z.land a b) b = 0%Z).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.ldiff_spec, Z.land_spec, Z.bits_0. destruct (Z.testbit b n), (Z.testbit a n); reflexivity. }
  pose proof (Z.ldiff_le _ _ Hb E). lia.
Qed.

Lemma fwritex_callR : forall ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (q S L Fp : Z)
    (fl0 : byte) (j1 j2 : list byte) (lbfw : word) (B : Z) (content junk bs : list byte),
  rw_cells psegs m Fp (FILE_cells fl0 j1 (B + Z.of_nat (length content) + Z.of_nat (length junk)) (B + Z.of_nat (length content)) j2 lbfw) ->
  rw_cells psegs m B [CB (length content) content; CB (length junk) junk] ->
  Z.land (bv_unsigned fl0) 32 = 0%Z -> (2147483648 <= bv_unsigned lbfw mod 4294967296)%Z ->
  (0 < B)%Z -> (B + Z.of_nat (length content) + Z.of_nat (length junk) < 2^64)%Z ->
  (Fp + 148 <= B \/ B + Z.of_nat (length content) + Z.of_nat (length junk) <= Fp)%Z ->
  bytes_at psegs m S bs ->
  Z.of_nat (length bs) = L ->
  (length bs <= length junk)%nat ->
  stk psegs m (q - 64) q ->
  mem_inv psegs m ->
  (64 <= q < 2^64)%Z -> (0 <= S)%Z -> (S + L < 2^64)%Z -> (0 <= Fp)%Z ->
  (Fp + 148 <= q - 64 \/ q <= Fp)%Z ->
  (B + Z.of_nat (length content) + Z.of_nat (length junk) <= q - 64 \/ q <= B)%Z ->
  (S + L <= q - 64 \/ q <= S)%Z ->
  (S + L <= B + Z.of_nat (length content) \/ B + Z.of_nat (length content) + L <= S)%Z ->
  (S + L <= Fp \/ Fp + 148 <= S)%Z ->
  evt psegs (fwritex_postZ ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               Fp fl0 j1 j2 lbfw B content junk S bs m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 L) (Z_to_bv 64 Fp) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x26674) fc None m (seg_rom psegs)).
Proof.
  intros. apply fwritex_call; try assumption. unfold wfile. idtac. idtac.
  split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; assumption.
Qed.
Definition K_set37 (K : midK) (bf : list byte) : midK :=
  MidK (K_pad K) (K_jk40 K) (K_jk8 K) (K_jk3 K) (K_jk12 K) bf (K_p1 K) (K_prefix K) (K_pl K) (K_plz K) (K_pfx K) (K_Ft K).
Lemma pow10_succ : forall s, (1 <= s)%Z -> (10 ^ s = 10 * 10 ^ (s - 1))%Z.
Proof. intros s Hs. replace s with (Z.succ (s - 1)) at 1 by lia. rewrite Z.pow_succ_r by lia. reflexivity. Qed.

Lemma rel_slice9 : forall (bf : list byte) (b : list Z) s,
  (forall i, (s <= i < 9)%Z -> nth_error bf (Z.to_nat i) = Some (Z_to_bv 8 (znth b i))) ->
  (9 <= length bf)%nat -> (9 <= length b)%nat -> (0 <= s <= 9)%Z ->
  firstn (Z.to_nat (9 - s)) (skipn (Z.to_nat s) bf) = zb (zsub b s (9 - s)).
Proof.
  intros bf b s REL Lbf Lb Hs. rewrite zb_zsub by lia. unfold zb.
  apply nth_error_ext. intros n.
  rewrite !nth_error_firstn.
  destruct (PeanoNat.Nat.ltb_spec0 n (Z.to_nat (9 - s))); [|reflexivity].
  rewrite !nth_error_skipn, nth_error_map.
  replace (Z.to_nat s + n)%nat with (Z.to_nat (s + Z.of_nat n)) by lia.
  rewrite (REL (s + Z.of_nat n)%Z) by lia.
  destruct (nth_error b (Z.to_nat (s + Z.of_nat n))) as [v|] eqn:E.
  - cbn [option_map]. f_equal. f_equal. unfold znth. destruct (Z.ltb_spec0 (s + Z.of_nat n) 0); [lia|].
    erewrite nth_error_nth; [reflexivity | exact E].
  - apply nth_error_None in E. lia.
Qed.
Lemma zx32_wval : forall ws i, zx32 (wnth ws i) = Z_to_bv 64 (wval ws i).
Proof. intros. unfold zx32, wval. f_equal. Qed.
Lemma dot_bytes : forall m, mem_inv psegs m -> bytes_at psegs m 66482 [Z_to_bv 8 46].
Proof.
  intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma rel_slice : forall (bf : list byte) (b : list Z) s n,
  (forall i, (s <= i < 9)%Z -> nth_error bf (Z.to_nat i) = Some (Z_to_bv 8 (znth b i))) ->
  (9 <= length bf)%nat -> (9 <= length b)%nat -> (0 <= s)%Z -> (0 <= n)%Z -> (s + n <= 9)%Z ->
  firstn (Z.to_nat n) (skipn (Z.to_nat s) bf) = zb (zsub b s n).
Proof.
  intros bf b s n REL Lbf Lb Hs Hn Hsn. rewrite zb_zsub by lia. unfold zb.
  apply nth_error_ext. intros k.
  rewrite !nth_error_firstn.
  destruct (PeanoNat.Nat.ltb_spec0 k (Z.to_nat n)); [|reflexivity].
  rewrite !nth_error_skipn, nth_error_map.
  replace (Z.to_nat s + k)%nat with (Z.to_nat (s + Z.of_nat k)) by lia.
  rewrite (REL (s + Z.of_nat k)%Z) by lia.
  destruct (nth_error b (Z.to_nat (s + Z.of_nat k))) as [v|] eqn:E.
  - cbn [option_map]. f_equal. f_equal. unfold znth. destruct (Z.ltb_spec0 (s + Z.of_nat k) 0); [lia|].
    erewrite nth_error_nth; [reflexivity | exact E].
  - apply nth_error_None in E. lia.
Qed.

Lemma pad_callR : forall ra gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (q Fp C W L FL : Z)
    (fl0 : byte) (j1 j2 : list byte) (lbfw : word) (B : Z) (content junk : list byte) (canary : word),
  rw_cells psegs m Fp (FILE_cells fl0 j1 (B + Z.of_nat (length content) + Z.of_nat (length junk)) (B + Z.of_nat (length content)) j2 lbfw) ->
  rw_cells psegs m B [CB (length content) content; CB (length junk) junk] ->
  Z.land (bv_unsigned fl0) 32 = 0%Z -> (2147483648 <= bv_unsigned lbfw mod 4294967296)%Z ->
  (0 < B)%Z -> (B + Z.of_nat (length content) + Z.of_nat (length junk) < 2^64)%Z ->
  (Fp + 148 <= B \/ B + Z.of_nat (length content) + Z.of_nat (length junk) <= Fp)%Z ->
  rw_cells psegs m 186200 [C8 (Z_to_bv 64 388408)] -> rw_cells psegs m 388408 [C8 canary] ->
  stk psegs m (q - 368) q ->
  mem_inv psegs m ->
  (0 <= C < 256)%Z -> (-2^31 <= W < 2^31)%Z -> (0 <= L < 2^31)%Z -> (0 <= FL < 2^32)%Z ->
  (W - L < 256)%Z ->
  (pad_n W L FL <= Z.of_nat (length junk))%Z ->
  (388408 + 8 <= q - 368)%Z -> (q < 2^64)%Z ->
  (q <= Fp < 2^64)%Z -> (q <= B)%Z ->
  evt psegs (pad_postZ ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               Fp fl0 j1 j2 lbfw B content junk canary C (pad_n W L FL) m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Fp) (Z_to_bv 64 C) (Z_to_bv 64 W) (Z_to_bv 64 L) (Z_to_bv 64 FL) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x27ec4) fc None m (seg_rom psegs)).
Proof.
  intros. apply pad_call; try assumption.
  - unfold wfile. idtac. idtac.
    split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; assumption.
  - unfold ssp_cells, got_ssp, ssp_guard. idtac. idtac. split; assumption.
Qed.

Lemma fint_d : forall k big a r d o d' o', fmt_fp_fint k big a r (d, o) = Some (d', o') -> (d <= r + 1)%Z -> d' = (r + 1)%Z.
Proof.
  induction k as [|k IH]; intros big a r d o d' o' H Hd; [discriminate H|].
  rewrite fmt_fp_fint_step in H. destruct (Z.leb_spec0 d r).
  - unfold fmt_fp_fint_body in H. destruct (fmt_u (znth big d) (zrepeat 0 37) 9) as [[s b]|]; [|discriminate H].
    destruct (if negb (d =? a) then _ else _) as [[s1 b1]|]; [|discriminate H].
    apply IH in H; lia.
  - injection H as <- <-. lia.
Qed.
Lemma F2_extends : forall o big z p fl d o2, ffp_F2 o big z p fl d = Some o2 -> extends o o2.
Proof.
  intros o big z p fl d o2 H. unfold ffp_F2 in H.
  destruct (fmt_fp_ffrac BIG_FUEL big z _) as [[[d3 p3] o3]|] eqn:E; [|discriminate H].
  apply ffrac_extends in E. apply pad_extends in H.
  eapply extends_trans; [|eapply extends_trans; [exact E | exact H]].
  destruct (negb (p =? 0) || negb (Z.land fl ALT_FORM =? 0))%Z; [apply extends_out | apply extends_refl].
Qed.

Lemma landW_sign : forall x, (-2^63 <= x < 2^63)%Z -> (Z.land x 18446744073709551615 < 9223372036854775808 <-> 0 <= x)%Z.
Proof. intros x Hx. rewrite land_W64. change 9223372036854775808%Z with (2^63)%Z. Z.div_mod_to_equations. lia. Qed.

Lemma rel_sliceN : forall (bf : list byte) (b : list Z) N s n,
  (forall i, (s <= i < N)%Z -> nth_error bf (Z.to_nat i) = Some (Z_to_bv 8 (znth b i))) ->
  (Z.to_nat N <= length bf)%nat -> (Z.to_nat N <= length b)%nat -> (0 <= s)%Z -> (0 <= n)%Z -> (s + n <= N)%Z ->
  firstn (Z.to_nat n) (skipn (Z.to_nat s) bf) = zb (zsub b s n).
Proof.
  intros bf b N s n REL Lbf Lb Hs Hn Hsn. rewrite zb_zsub by lia. unfold zb.
  apply nth_error_ext. intros k.
  rewrite !nth_error_firstn.
  destruct (PeanoNat.Nat.ltb_spec0 k (Z.to_nat n)); [|reflexivity].
  rewrite !nth_error_skipn, nth_error_map.
  replace (Z.to_nat s + k)%nat with (Z.to_nat (s + Z.of_nat k)) by lia.
  rewrite (REL (s + Z.of_nat k)%Z) by lia.
  destruct (nth_error b (Z.to_nat (s + Z.of_nat k))) as [v|] eqn:E.
  - cbn [option_map]. f_equal. f_equal. unfold znth. destruct (Z.ltb_spec0 (s + Z.of_nat k) 0); [lia|].
    erewrite nth_error_nth; [reflexivity | exact E].
  - apply nth_error_None in E. lia.
Qed.
