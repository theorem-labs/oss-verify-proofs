(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/F_fmt_fp_pre4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 4 of its 404 lines of code are new or changed and 7 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzFP/P/F_fmt_fp_pre4.v of this fuzz target, with its module paths changed. *)
(* reloc-zl14g5 d96b5ccf4f9c1a5c74c292068cc46d68 *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(* reloc_lits: moved to the unpatched link (inv3) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P Require Import F_memset F_memcpy F_fwritex F_pad F_divtf3_main FmtFp_split FmtFp_splitR FmtFp_splitH F_fmt_fp_lib F_fmt_fp_calls F_fmt_fp_pre F_fmt_fp_pre2 F_fmt_fp_pre3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fmt_fp_pre4 () := KReplay.lz_vm "##NwI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2lt!sB<3opp!sC=powK!t]?2!sD=8positive!sKI3!sKG1C!ut78eq_ind_r!u><6modulo!vZ82eq00C45stdpp9bitvector;definitions8bv_swrap!v&>N02!ve=sub!sC<4lxo!u0=4land!uN=shift!sd=3abs!sC>d!t$=7div_mod!w783not!y,@1!tC=mul!sC=div!sC<=mod_pos_bou!v1>2le!siAneg!si25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!yp;1!z229Datatypes:comparison!}q>7!sL%!uJ=>pow!v5$nonneg!{I84True!t3>:pow!sf&K!t};4list02I4!sj&9micr!v1$:ZM!s1';!t#%Proof00K!sRM3!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N2!taK5!sOK7!sOK4!sO67EnvRing3Pol01!}]@3!u\N1!y0B!{O=!sF%!x|76VarMap1t!tX8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!w6C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!z68!t|37!sJF4K!uHL1!yZ>5PExpr!sI8!st13Op2!y9?!us$!sF=6option!xW8!tZ2!sIF3!sIE5!vbF5!ulI3!sMI5!tcE6!sIE7!sIE4!z`<8B!uQ&!sH6!~U-CZ!sT$Checker_sou!{=?bool00K!sFA1!t@A=!t@0!sR6!~,&4f!|p5!#;$$5False00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4GzFP2SF;SFW1_lemmas:swrap32_eq!#<<;;lt_ge_cases!#EH8or!#4EG3!#B[76!#Fl$!tM<8abs_spec!t0F6!vNt3Lib7ZBridge<zb_lxor_one!#E]<8!sI$0!#I4=?!#Fd$_div_pow2!y769SatDivModCZ_mod!#@\%!s,&!u\ySFModel8land_W64".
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
  intros v Hv. rewrite rot10_eq by lia. cbv zeta.
  pose proof (Z.div_mod v 10 ltac:(lia)) as Ev. pose proof (Z.mod_pos_bound v 10 ltac:(lia)) as Rs.
  set (q := (v / 10)%Z) in *. set (s := (v mod 10)%Z) in *. clearbody q s. subst v.
  replace ((10 * q + s) * 3435973837)%Z with ((2 * q + s * 3435973837) + (8 * q) * 2^32)%Z by lia.
  rewrite Z.mod_add by lia.
  assert (Hs : (s = 0 \/ s = 1 \/ s = 2 \/ s = 3 \/ s = 4 \/ s = 5 \/ s = 6 \/ s = 7 \/ s = 8 \/ s = 9)%Z) by lia.
  change (2^32)%Z with 4294967296%Z. change (2^31)%Z with 2147483648%Z.
  destruct Hs as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]; mlia.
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
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre4 ()) [] "#$uop%1p%2p%3p%4p'2g0000S10g000NS11g000iS12g001ES13g001bS14g002?S15g002]S16g003BS17O1O1S18Q!s@$3gS19Q!s%,!sD&:!s,%;O1S1<O2S1=O1S1>f0O2Q12f0Q1=O2O2g004LS1?Q!t\$4jS1@f1Q14Q!t,$Q16!s%4!t-&AO1!s/%BO1S1CO1S1DO2S1EO2S1F!su%5JS1G!s1&dS1Hg006KS1IQ!s[%Jg006iS1Kg007FS1Lf0g007dS1MQ1HQ!sF$8BS1N!s4%f0O2S1OQ1<O2O2!tl$9!s%~!s%x;!vT%!s$~!s$:S1PO2S1QO2Q1Q!xg&8bS1Rf2O1O3i201zpB0120Q!x{$Q1KQ1@g009?S1SQ1F!x|:!s%\C!u&E!s$3S1TO1S1U!xk&6Q!s6%VO1S1WO2Q!s@%0Q!z2$f0f2O3!uI%g009\S1XQ1SQ!{F%!uBq!s%8V!uGE!s$CS1Y!uM+W!wy$:=S1Z!uW%Q1Wg00:VS1[O3S1\O1S1]!sA'!u^$2Q!sf+S1^Q1Sg00;4S1_!sa%;QS1`Q1^!t&$O2Q1@!s3,O3pB1000g00;nS1a!s@'Q12Q1[!s1$S1bQ11g00<US1c!s<$@!tG&3!tG/d!sT&e!sd&e!t1&!t/+=1S1fQ!sN&!sI$WQ1[O2S1gQ11!s7'!t&'4!t&/h!t&&iO2Q1cQ1i!s_$!t&/XS1jQ!sN&Q1\!v>'`!st&5!st/k!sL&[!ut->>S1lQ!sA+!sg+!t]'6!sg/m!sL&m!sg'!t7$!s<'!s\-7Q!xH1!sC$Xf8!s=&!xP+Y!t[$S1nO1!{<&9!sh$_!sA$`f9!sW$O2Q1@!s2+!tJ,a!s:&!w{'YO2S1o!vr$!wv&f:!s<&p!sL&p!sk&!si'f!sH&!sC$!t\$2!wZ'YQ1@f;!sf&qO!wG%q!wG0Q1j!sH&Q1n!wA+f<!s9&!w-+Q1l!s;+!sN+@f=!s9$f=!vl-!s:&!sG&>!s3'f5g00>dS1rg00?>S1sg00?dS1t!uo'O2Q1oeO1!ut+!#9D$u!#;R%!sH$f=Q1rQ1sQ!s]&!{}&beO1S1v!s`,8O2S1wQ12f8!sK&S1xg00@ES1yQ18Q!#<_$z!w>'!sV${!w;'!sB$|!sB'=!vJ'S1}!s/'~!sQ'8O2S20g00@mS21g00AIS22!t0%f1O3pB0000i212HapB0121S23Q20Q2!xQ+!t-+pB1!sF$4f1!u\18!u\%{eS25O1S26Q1}!v~$!s%,g00AmS27g00BMS28g00C9S29g00CeS2:!sI%DNS2;!s1%E7S2<Q!s%1g00EVS2=O1O1S2>O1S2?O1S2@O1S2AO1S2BO2S2CQ!sv$Q!sq$Q2?O2S2D!s4'=O2S2EO3S2FO3S2Gg00F5S2HQ!tR'FaS2I!s1%GJS2J!u6$WO2Q!s\%K!sO+H3S2L!s1&\!s-%I=S2M!#@n$2S2N!tB'<Q2BO1S2OO2S2PO3S2Q!tq'!tz+L!s+$!sY+@O2S2RO3S2S!s9'>O2S2TO3O3S2UO3O3g00I[S2VO2S2!to$7Q28Q29!sy4CO3S2X!s=4DO3S2Y!uN&ZO3S2[Q!v#'Q!u_'Q2P!vm1AO2S2\!s:'R!sm$!s$%Q2V!#>U%JGS2]Q28O1!tv&JgS2^!s7$g00KGS2_!sd$_!vU%KeS2`Q10f4O2S2af2g00LCS2bQ10O1O4f1!sQ%Q!sL%5O2S2cf3Q!sG+O4g00LaS2d!s7$g00M?S2eg00McS2f!s;'NNS2gg00NmS2hQ2hg00OMS2iQ2eQ!sL&Q2gQ!sB$Q2ig00OmS2j!sB:PQS2k!sB:Q5S2l!uS%Q`S2mQ1!#3$$S2ng00RCS2oQ!s<&[O2S2p!u8$RjS2qO7O6g00SJS2rQ2hO1Q!t49Q!t/'SlS2s!sq$6!z9+tQ2og00TOS2u!sL%U2S2v!vb$nQ!sU&9!sX+!sZ$wO3!s@-!so&xO3O4Q!td$8Q!t_+!vM;UUS2y!t{9!u:>Q2pg00V9S2z!tO'7O2S2{!tH&S2|!sfB{g00V`S2}!vs'WO2S2~!u0'7S30!u3B!s=<j!uEV~Q2oQ2p!tM'6S31Q!x;GQ!ws$Q2x!u='UO2S32O3!sv$!sB%v!t0'!vG%AO2S3!}2${!wpMQ!wkVg00WGS34!s1&jS35!tX$!tw%8O2S36Q1I!#Kf$3S37O2S38Q2}Q2t!x6'39!uuBtQ2}Q37!sV+:O7Q!{lJXMS3!#4O${Q!vQ+!tH,<O8!s$%g00Y0!sp,iO2S3=g00YRf0f2Q1rg00ZDS3>g00ZdS3?O2Q1GQ!s6$[Df0f2O2Q3?O3dg00\!#:|$[f1O3O4S3@i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x!#KF$7i284__x4!s4$8i294__x5!s4$9Q!#<Y0Q1ng00\OS3A!#A'&GQ1!uS$!#C~%f5O2f3!#Cn-!#?~&1O2S3BQ12f1!#@K'\Q!so'S3C!#J<'f5!#ER%!sz%Wf6!sz62Q1>f4O2Q12f4Q1=O2S3D!vo%10Q1Kf4!sk$f5!s\'!s+8125!s+$6!s+$7!s+$8!s+$9f0f7f>f6fEf=f<f4fCfDO9i2:7__arith!w-$:i2;7__sat10!s7$;i2<6!s7$9!s6$<!s<'=2H!sH%=i2>2H5!s2$>i2?2r!s>%?i2@2q!s2%@i2A2H8!s2$Ai2B2H7!s2$Bi2C2H6!s2$C!sh'D2H4!s2$Di2E1r!s1$Ei2F1q!s1$Fi2G2H3!s2$Gi2H2H2!s2$Hi2I2H1!s2$I!th'J1H!s1$J!#W|$Q1FO2S3Eg00\lS3FQ1FO1O6!w+&3Ef1O3!#TA$f!#R;+!sa'KQ1L!#N/%EO2S3GQ!#Y1&Q1Nf0!#Xy'PO2S3HO2Q3H!s7%Rf3O1!#R}&!#UH&`f2!xU$!t59!t'&O!st&IO2Q3I!st6g00^Wf2Q1[O2g00_<S3JQ12!s8&S3K!zl&2O2S3LO2Q!sE%3!#J{%!sB$3O2S3M!ub94!ub&N!ub-`!zJ&!ub+OO2Q3O!tl'4O1O3f0!{/&!t5$X!{i&S3P!#N-,U!#N-$3Q!#N-'6!|2'UQ1`f6!sZ&RO2!#Oc%U!#N1-S3SQ1a!sL+T!#I[&!s4$U!#N7/7!s<&V!|n$Q3V!sq&!so'WQ1f!sK+X!so$U!#N=/UQ1@f8!sG&Y!vX%3Y!#N=/S3ZQ1j!sK+[Q3Q!#NC+9!~`&!#NC'S3\Q1l!s>&S3]!sT-@f:!~I%:!sS,^Q1`!s=&S3_!sM&;!s6&`!s6$Xf<!wr&a!w&-E!w&&bO1S3c!w,&=!w,'E!#OK%E!x&%@!s2+!tH,dQ1a!s=&S3e!w&'!s4$f!w&0>!s<&g!w&&g!sq&!so'hQ1f!sK+i!so$E!zc&j!w,'EQ1@f?!sJ&k!w,&k!w,2lQ1j!sK+mQ3b!w,,@!s<$!w,0nQ1l!s>&S3o!sT-@fA!s<$fA!sS,pQ1`!s=&S3q!sM&B!s6&rQ10f5!#O50!vW%3feO1S3s!u=$!#RC&!sA$S3t!#RF2!|G%3U!sY$u!sY$!#R<&!sA$S3vQ!#R7%DO2S3wQ!#R++D!t;$!t|'x!s/'y!#Q<%!#Qd%D!#Qd+!#Q^%3z!#Q^0!uF${!#9+,1S3|Q1zQ1~Q23Q24Q26Q1}f4Q25O1S3}Q3xp-!#<%10!#M\3!#O%'OO1O2S3~!s?'XQ!#NL$!#MJ,I!s+$!#PA$Y!#PA%!sB&!s^,P!#Ob3S!s`1UO2S4!tH/=!tH$41!#N#&!#N',!t}'H!#NO,!s/%D!s/&41!t+&40!t^$O3S42!sh+Q!#Nf,Q!#Na%Q!#N\,!#N1%3O2S43f2Q2c!#NM-af5!#NC-Q!#N>%!#EMmQ2pQ!#J5+6!#Ka'!v/$4!#Ce%!shA44Q2}Q!#F,$!#Ez%CO1O3S45!#J?'!#J<~!#J<145!#J<246!#J<It!#I~245Q2wO3Q44!#Is~!wL+33!w7H33!w7$2!#N=+4!w#~!w#432!w#2!v|[32Q2{O3Q33!v|-S4!w#E!#LRD!tl+!wsZ39g00_VS49!sE7f7O6!#MPI!#O#%!#]L'!uz$!#T#&!#MJ&O8O8Q3=Q3@pB212!#Ep$!#F&$!#KW$!#KO$6!#Kq$!#Ki$!#Ka$i2K4__p!#LO$K!#6l5!#K@'4O2S4:!#B>%!#9x%b!#K@+4;!#=}%3!#=}'f5O2f6!#K80!sh+!#:/%Q!sh-<!sh&5!#Bn'f4!sh32f5!#AY/>f6O2f:O!#Ky&!vF&f6!#Kw?!#L'I!s+$K!#E'$LQ1=O2f9f:f@fLfAf8f?f7fFfGfKO!#Ke$:i2L!#L4%!wH%L!s+$;!s+$!#L0'M!sI&!#JQ$M!sO-=!s+$>!s+$?!s+$!x=%A!s+$B!s+$C!sJ-D!s+$E!s+$F!s+$G!s+$!#KB$I!sz-J!v<1Q1`!#GA&4=O3g00`:S4>!sH0!#KL97!#=]$4?Q!#J<17!#J<+S4@!#yW,P!#Gl%!s]$AO2S4B!t+5f0Q1P!sq6!#zG-!y+$KQ4B!#Iv$4C!u8&D!#pm%!#xh0!tb4EQ1XQ!sS+!#vD-K!tv&4?O!#Jz$!t#&F!#SB'Q1`Q4F!#Sw'@!s3,!zX,a!s;'Q1b!#Ey-!t10!#IF$!v%$G!t;1H!#^R$4I!#FG$4I!t/&!t,'fQ!sI&Q!#v15!t,-9!t,&J!t,1K!t,&LO2Q1cQ4L!#q{2Q!sI&!#v?3!t&-:!t&&M!t&1N!s_&!#rJ-Q!s<+!#vM1!su-;!su&O!su1P!s_%4P!su,`Q!s<'!so8!#KI%4Q!so/!sV,X!#Jh&4RQ!#KT'>!#KT/>!#5%'g!#KM,4SQ1a!#J\&4TQ!#KB-!#JG$2Q3k!sa&!sZ'UQ1f!#JG&4VQ!#K,1!#J2%4W!wN&W!#K,04XQ1j!sK+Y!#JW+3q!#J~-4ZQ1l!#JQ&4[!sM-rfB!sL,\Q1`!#Jg&4]!vZ%fC!s6&^!sV$sQ3tQ1vQ1xg00`VS4_fFO1Q3J!#8G+FO!#[V'RfFO1fFO3O!#7#%fF!#74%!sF-Q13fFO1O3O2O2S4`Q1RfG!#3Y$3wQ3yQ3zQ!#In6Q!#Ig&!#9|6!#Im4!#qX-Z!#I]1K!#H22!sT,\Q2RO3S4a!#Ht79!#Iz3XQ2F!t+;PQ!#rF$!sk+!#HyB!#HX$!#Ht53!#I=%6O2O4O4S4b!#HyAg00a8S4c!#Doq2x!#eg&4dQ!#@J98O6S4eO7!t5Yx!#B</S4f!#C{F34!sb%O!#F1+!#J1[!#ICKx!#IC6!#LU$:O2O3Q2w!#EM/g!t_C!#oJ[!#n\P!#k+$!#k2%!#ll$PO2S4h!#KQ%hO3Q!#nr944!#ng%S4i!#KuK4f!#L?v!#nY%!zN'!zK;9O6S4j!x{-!#m_+!#G;^N4__x!s@%N!#GA$i2O4__p!#lj$O!#4T;!#67$3Lf6!#5y$3K!#9f%1Q13!$<6$O2O2Q!#GU'4!#GU+7O2f5!#9u-k!sr%!#e0%!$,\$4lQ!#lS,!#;M'f7!#;B0!#lc&8O2!#I0$!$3v,2f6!#Gj17O2f<!#7m+K!#ce%f7O3S4n!#Gc=!#GoNN!#Gu$!s+$O!#G{$O!#hZ%!v$$7fOO3f<fCf;fOf7fBf8fAf9fHfJfNO!#Fq$:i2P!#Gf%!x8%P!s+$!#Gl$;!s2-!#Gx$Pi2Q2z!#mY$Qi2R2H!s2%R!#GB,!#H>yHQ1JQ4CO2Q3FQ4C!#l^$LQ4A!wl$g00a\!s3$X!#GB%!#@$+7!#@$/7!#@$&4?!$7^0!s?%!#?z/!#E&$2Q4G!#?z/Q1f!#EL%!#?t/!#DQ$cQ4J!#D:2!#Ds%!#ck/!#D&$!#Ck0!s;'!sN+4Of;!#C<,!#Ch%!s@$QQ!#?U'!#>DEQ10!#<<&!#<8+`!|V$O2!#]\Z!$$3CQ2}Q!#\b,S4o!#3]'4o!#3SB!uV$t!}h$!#wF&!wJ-!|-%f0f8f7O!sd%:i2S!#u:$!#tt$Si2T!s6%!s~%Ti2U!s6%!sV%U!s<'V!s<%!#t\$V!sb%!z;-!z_HO2O6Q3Rf0O!#u]$Ji2W2Hn!uA$Wf0O1Q4:Q3PQ3SQ3TQ3WQ3XQ3ZQ3[Q3\Q3]Q3^Q!#m$$!#lv$3aQ3dQ3eQ3hQ3iQ3lQ3mQ3nQ3oQ3pQ!#iK$3r!xq-uQ3v!#D=IQ!#D12H!#CR,!s/%YQ!#d`/!#CR1!#eH-!#g72EQ41!#CGL!#e8$!$4d-!s2'!zRC!#_GD!#]Mb!#CF$t!#]M`!#<T95O6Q!$'rK!tY$!#];5!#<zQ!#\{1!#;O,!#\%$!#[u'!#\_'Uf2!#;4$!#41'3MQ11f6Q!$$b-[f4!#[b?!#:e6!#[J$Q1>fLO2!#[F%!#[B&!$#E$:!s+$!#[75!s+$!#[+~!#[+41[Q4=O3Q!#Zp$1[Q!#Z-'4A!s8$!sL%!#Yq,[O!#YqHA!#v9$4p!#TY%q!#Yq,!#YW%q!#YW74?!#?X%!s]$r!#YO0r!#YO-r!#YO6r!#YO=4G!t%/s!#X6%t!#;P%t!#Y=4s!#Y==!#;R%!ss&u!ss&v!#;o%v!#Y'4u!#Y':4M!sp/w!#Xq7w!#Xq:4O!sc/x!#X_%x!#X_/x!#X_44Q!s],!sD+4RQ4SQ4TQ4UQ4VQ4XQ4YQ4ZQ4[Q4\Q!#Um$!#Uc3Q!#U^%!#Tl{PQ2GO3Q!$FU7QQ2[!#T}APQ!#To3!#7a5!#SLCQ!#SGP4d!#n`G!#Kz&!#S%<4fQ4e!#QzF!#Pc~!#PcU2wQ2p!#PM,!#P4Nd!#:1Zj!#VPF!$?:'!#Oqq!#Oi-!#OaI!#OW&f2!#^f&3Kf6!#:R$kQ!#N~3f7!}k-!#Ne-cQ1[!#PU%f<Q12f7!$kV%Q!#NQ}Q1>fOO!#NQ'Q13fOO1!#NVD!s+$!#NKA!s+$Q!s+$!#N?~!#N?/p!#N?%p!#N?-!$9l$cFQ4A!s=$!#G-0X2Hp!xY$Xf0O1n2001000010211000!s'$i2Y1o!sW$YQ1Nf2Q1<!sz%h!s2$g00dQf2!#M4%LQ3!$/r&3N!#J/,00!#6RG!#Lw4!#EK$!#52+!#DFE!#[N$<!#_#'!{t;Q1|f!$A3$!xA%!#Jw$T!s+$U!s2-!#K=%i2Z!#KS$!v\%ZO3O6!#?@&@!uw&O2f0O6i2[2E!#uJ$[Q1Mf1!#Rf&eBf1O1O6i2\2He!w?$\i2]1!s1%]o").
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
