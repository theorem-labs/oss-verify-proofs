(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec Require PrintfFormats.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3 Require Import GzPrintf GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Common Require SoftFloat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require SoftFloat FmtFp FmtFpDig FmtFpF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P Require FmtFp_factsNF.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzPf80 () := KReplay.lz_vm "##a-I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!tS<6modulo!sF=shiftr!t3G!u|==mod_pos_boundK!wH72eq01I!s@;0!sZ29Datatypes4list01I4!tI&9micromega:ZM!s1';!t^%Proof!xp4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!yu?!sF$1!t@A=!t@0C!y7<4findC!{J78eq_ind_r!#33<mul!|,9or00C;9OSSVerify6!{M$s4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only7PlainE04GzC36GzPf803GNF7dnonfin!tq=eqb!sC=add!#3kAl!sc=su!t$=4log2!uw~!uw&FF4df!#7t=8eqb_spec!z&<7reflect00!xr83notC:!u=m4GzFP4Spec8FmtFpDig5d_expK!y];1!#6dA2K!#6dL3!~lD5Psatz!#:^-!tC23nat!sEC1!taN2!taK6!s{N1!#8|?2!#8^E8!sJF5!#6ZH3!#7LD!vn=6option!u&H6!t7E!tZF5!sIE7!#AW=N!x@F!v5$!#@#<?!#4#$_mul_pow2!|%<2!#98<prod00!#=k';setoid_ring<Ring_polynom!uH&!#=j+!sP/:!tg%Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK5!sPL7!sPL4!sPL9!sPL!#F9<4to_N!wx84True0!vY9!t20>mk_monpol_lis!#Hy=opp!sC<7quotrem!xqE3Mon!yAG3Pol!y?:!sN2eq!sLE:norm!y:%!#9o76!#?c$!~UF7!#?h75False!#?k~!#?k&FD!#:`$!#;mn!t877dexp_of!xa<;log2_nonneg!sK<9!sK$spec!sI<>pow_pos!sq&I!{3=!#QS<:pow!tY'!x159SatDivModCZ_mod!sP&!u2C7div_mo!#C9<3div!sC<=!t7$eg!#OV$!sM+5!t`$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!yzv3S133Lib9LiaTuning9zify_done!#8E;:comparison!wb>7!sL%e!#>c?3!}0F!#5\=suc!yw=;le_gt_cases!wu=pow_le_mono_r!#='D4!#L2;transC5!#=I'!#=A%6IntDef!#XA$!sE?add!sE?sub!tI87f_equa!#J_<9pow_ad!#Mw>!|U$succ_r!#9J73and!#?0=Amul!|jJ!sQ$lt!w5%pos!w98!#Eo74!wb>3Pol!#I8-!#\>5!y[=:!#A>%1_l!tZK5!sOK7C9!}jm3GzH;GzioHarness:f32_to_f64".
Local Open Scope Z_scope.

Module CSF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Common.SoftFloat.
Module GSF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec.SoftFloat.
Module GF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec.FmtFp.
Module GFD := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec.FmtFpDig.
Module GFF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec.FmtFpF.
Module GNF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P.FmtFp_factsNF.

Local Notation FPP := F_fpglue.FPP_gz.

(* ------------------------------------------------------------------------- *)
(* The pieces of one conversion                                               *)
(* ------------------------------------------------------------------------- *)

(** A conversion with no flags and no width: its pieces are the prefix, the precision's zeros, then the body. *)
Lemma tail00 : forall cnt p prefix body,
  0 <= cnt -> Z.max p (zlength body) - zlength body < 256 ->
  cnt + zlength prefix + Z.max p (zlength body) <= INT_MAX ->
  exists ps, tail_pieces cnt 0 0 p prefix body = Some (ps, cnt + (zlength prefix + Z.max p (zlength body)))
    /\ zlength (concat ps) = zlength prefix + Z.max p (zlength body).
Proof.
  intros cnt p prefix body C0 PB CB. unfold tail_pieces. cbv zeta.
  set (n := zlength body) in *. set (P := Z.max p n) in *. set (pl := zlength prefix) in *.
  assert (N0 : 0 <= n) by (unfold n, zlength; lia). assert (L0 : 0 <= pl) by (unfold pl, zlength; lia).
  assert (Pn : n <= P) by (unfold P; lia).
  rewrite (proj2 (Z.ltb_ge (INT_MAX - pl) P)) by lia.
  rewrite (Z.max_r 0 (pl + P)) by lia.
  rewrite (proj2 (Z.ltb_ge (INT_MAX - cnt) (pl + P))) by lia.
  unfold pad_pieces. rewrite !Z.leb_refl, !orb_true_r.
  change (negb (Z.land 0 (Z.lor LEFT_ADJ ZERO_PAD) =? 0)) with false. cbn [orb].
  destruct (Z.leb_spec P n) as [HPn|HPn].
  - exists ([] ++ [prefix] ++ [] ++ [] ++ [body] ++ []). split; [reflexivity|].
    cbn [concat app]. unfold zlength in *. rewrite !length_app. cbn [length]. lia.
  - rewrite (proj2 (Z.leb_gt 256 (P - n))) by lia.
    exists ([] ++ [prefix] ++ [] ++ [zrepeat 48 (P - n)] ++ [body] ++ []). split; [reflexivity|].
    cbn [concat app]. unfold zlength, zrepeat in *. rewrite !length_app, repeat_length. cbn [length]. lia.
Qed.

(** An integer conversion with no flags, width or precision: at most a sign and 20 digits, or "0". *)
Lemma int00 : forall cnt argi prefix body, 0 <= cnt <= 1000 -> zlength prefix <= 1 -> zlength body <= 20 ->
  exists ps r, int_pieces cnt 0 0 (-1) false argi prefix body = Some (ps, r) /\ zlength (concat ps) <= 22.
Proof.
  intros cnt argi prefix body C0 PL BL. unfold int_pieces. cbn [andb].
  rewrite andb_false_r.
  assert (N0 : 0 <= zlength body) by (unfold zlength; lia). assert (L0 : 0 <= zlength prefix) by (unfold zlength; lia).
  destruct (tail00 cnt (Z.max (-1) (zlength body + (if argi =? 0 then 1 else 0))) prefix body) as (ps & E & L).
  - lia.
  - destruct (argi =? 0); lia.
  - destruct (argi =? 0); unfold INT_MAX; lia.
  - exists ps, (cnt + (zlength prefix + Z.max (Z.max (-1) (zlength body + (if argi =? 0 then 1 else 0)))
                                          (zlength body))).
    split; [exact E|]. rewrite L. destruct (argi =? 0); lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The harness's one-directive formats                                        *)
(* ------------------------------------------------------------------------- *)

Lemma gvs_concat : forall F fmt args,
  gvs_of F fmt args = option_map (fun x => concat (fst x)) (printf_pieces_f F (fmt ++ [0]) (map gz_parg args)).
Proof. intros F fmt args. unfold gvs_of. destruct (printf_pieces_f _ _ _) as [[ps r]|]; reflexivity. Qed.

Lemma pp_D : forall F a, printf_pieces_f F [37; 100; 0] [a] =
  match conv_pieces_f F 0 (mkDir 0 0 (-1) false 100 T_INT) a with
  | Some (ps1, c) => Some ([] :: ps1 ++ [], c) | None => None end.
Proof. intros. reflexivity. Qed.
Lemma pp_F : forall F a, printf_pieces_f F [37; 102; 0] [a] =
  match conv_pieces_f F 0 (mkDir 0 0 (-1) false 102 T_DBL) a with
  | Some (ps1, c) => Some ([] :: ps1 ++ [], c) | None => None end.
Proof. intros. reflexivity. Qed.
Lemma pp_C : forall F a, printf_pieces_f F [37; 99; 0] [a] =
  match conv_pieces_f F 0 (mkDir 0 0 (-1) false 99 T_INT) a with
  | Some (ps1, c) => Some ([] :: ps1 ++ [], c) | None => None end.
Proof. intros. reflexivity. Qed.
Lemma pp_S : forall F a, printf_pieces_f F [37; 115; 0] [a] =
  match conv_pieces_f F 0 (mkDir 0 0 (-1) false 115 T_PTR) a with
  | Some (ps1, c) => Some ([] :: ps1 ++ [], c) | None => None end.
Proof. intros. reflexivity. Qed.

Lemma conv_D : forall F v, conv_pieces_f F 0 (mkDir 0 0 (-1) false 100 T_INT) (PA_i v) =
  let '(argi, prefix) := if INTMAX_MAX <? v mod 2 ^ 64 then ((- (v mod 2 ^ 64)) mod 2 ^ 64, [45])
                         else (v mod 2 ^ 64, []) in
  int_pieces 0 0 0 (-1) false argi prefix (dec_digits argi).
Proof. intros. reflexivity. Qed.
Lemma conv_C : forall F c, conv_pieces_f F 0 (mkDir 0 0 (-1) false 99 T_INT) (PA_i c) =
  tail_pieces 0 0 0 1 [] [c mod 256].
Proof. intros. reflexivity. Qed.
Lemma conv_S : forall F s, conv_pieces_f F 0 (mkDir 0 0 (-1) false 115 T_PTR) (PA_s s) =
  if INT_MAX <=? zlength s then None else tail_pieces 0 0 0 (zlength s) [] (firstn (Z.to_nat (zlength s)) s).
Proof. intros. reflexivity. Qed.
Lemma conv_F : forall F dd, conv_pieces_f F 0 (mkDir 0 0 (-1) false 102 T_DBL) (PA_g dd) =
  match F (CSF.f128_of_d dd) 0 (-1) 0 102 with
  | Some (out, r) => if (r <? 0) || (INT_MAX <? r) then None else Some ([out], r)
  | None => None end.
Proof. intros. reflexivity. Qed.

Lemma gvs_d : forall v, exists out, gvs_of FPP FMT_D [GaInt v] = Some out /\ zlen out <= 22.
Proof.
  intros v. rewrite gvs_concat. unfold FMT_D. cbn [map gz_parg app]. rewrite pp_D, conv_D.
  pose proof (PrintfFormats.dec_digits_length (v mod 2 ^ 64)) as D1.
  pose proof (PrintfFormats.dec_digits_length ((- (v mod 2 ^ 64)) mod 2 ^ 64)) as D2.
  destruct (INTMAX_MAX <? v mod 2 ^ 64).
  - destruct (int00 0 ((- (v mod 2 ^ 64)) mod 2 ^ 64) [45] (dec_digits ((- (v mod 2 ^ 64)) mod 2 ^ 64)))
      as (ps & r & E & L); [lia | reflexivity | unfold zlength; lia |].
    rewrite E. eexists. split; [reflexivity|]. cbn [fst concat app]. rewrite app_nil_r.
    unfold zlen, zlength in *. exact L.
  - destruct (int00 0 (v mod 2 ^ 64) [] (dec_digits (v mod 2 ^ 64))) as (ps & r & E & L);
      [lia | unfold zlength; cbn; lia | unfold zlength; lia |].
    rewrite E. eexists. split; [reflexivity|]. cbn [fst concat app]. rewrite app_nil_r.
    unfold zlen, zlength in *. exact L.
Qed.

Lemma gvs_c : forall c, exists out, gvs_of FPP FMT_C [GaInt c] = Some out /\ zlen out <= 1.
Proof.
  intros c. rewrite gvs_concat. unfold FMT_C. cbn [map gz_parg app]. rewrite pp_C, conv_C.
  destruct (tail00 0 1 [] [c mod 256]) as (ps & E & L);
    [lia | unfold zlength; cbn [length]; lia | unfold INT_MAX, zlength; cbn [length]; lia |].
  rewrite E. eexists. split; [reflexivity|]. cbn [fst concat app]. rewrite app_nil_r.
  unfold zlen, zlength in *. rewrite L. cbn [length]. lia.
Qed.

Lemma gvs_s : forall s, zlen s <= 16 -> exists out, gvs_of FPP FMT_S [GaStr s] = Some out /\ zlen out <= 16.
Proof.
  intros s Hs. rewrite gvs_concat. unfold FMT_S. cbn [map gz_parg app]. rewrite pp_S, conv_S.
  assert (S0 : 0 <= zlength s) by (unfold zlength; lia).
  rewrite (proj2 (Z.leb_gt INT_MAX (zlength s))) by (unfold INT_MAX, zlen, zlength in *; lia).
  rewrite firstn_all2 by (unfold zlength; lia).
  destruct (tail00 0 (zlength s) [] s) as (ps & E & L); [lia | lia | unfold INT_MAX, zlen, zlength in *; cbn; lia |].
  rewrite E. eexists. split; [reflexivity|]. cbn [fst concat app]. rewrite app_nil_r.
  unfold zlen. fold (zlength (concat ps)). rewrite L. unfold zlen, zlength in *. cbn [length]. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* "%f" of a float widened to double                                         *)
(* ------------------------------------------------------------------------- *)

(** c3's binary128 widening is libiec's (the same text in Common/SoftFloat and GzFP/Spec/SoftFloat).  The helpers
    are equated first and rewritten, so no conversion ever unfolds the widening's arithmetic on an open double (a
    plain [reflexivity] on the two widenings does not finish). *)
Lemma e_ones : CSF.ONES64 = GSF.ONES64. Proof. reflexivity. Qed.
Lemma e_m32 : CSF.M32 = GSF.M32. Proof. reflexivity. Qed.
Lemma e_wrap : CSF.wrap64 = GSF.wrap64. Proof. unfold CSF.wrap64, GSF.wrap64. rewrite e_ones. reflexivity. Qed.
Lemma e_lo64 : CSF.lo64 = GSF.lo64. Proof. unfold CSF.lo64, GSF.lo64. rewrite e_wrap. reflexivity. Qed.
Lemma e_add64 : CSF.add64 = GSF.add64. Proof. unfold CSF.add64, GSF.add64. rewrite e_wrap. reflexivity. Qed.
Lemma e_sub64 : CSF.sub64 = GSF.sub64. Proof. unfold CSF.sub64, GSF.sub64. rewrite e_wrap. reflexivity. Qed.
Lemma e_mul64 : CSF.mul64 = GSF.mul64. Proof. unfold CSF.mul64, GSF.mul64. rewrite e_wrap. reflexivity. Qed.
Lemma e_shl64 : CSF.shl64 = GSF.shl64. Proof. unfold CSF.shl64, GSF.shl64. rewrite e_wrap. reflexivity. Qed.
Lemma e_not64 : CSF.not64 = GSF.not64. Proof. unfold CSF.not64, GSF.not64. rewrite e_ones. reflexivity. Qed.
Lemma e_mk128 : CSF.mk128 = GSF.mk128. Proof. reflexivity. Qed.
Lemma e_isneg : CSF.is_neg64 = GSF.is_neg64. Proof. reflexivity. Qed.
Lemma e_sra63 : CSF.sra63 = GSF.sra63.
Proof. unfold CSF.sra63, GSF.sra63. rewrite e_isneg, e_ones. reflexivity. Qed.
Lemma e_sext32 : CSF.sext32 = GSF.sext32.
Proof. unfold CSF.sext32, GSF.sext32. rewrite e_sub64, e_m32. reflexivity. Qed.
Lemma e_inf : CSF.INF_HI = GSF.INF_HI. Proof. reflexivity. Qed.
Lemma e_impl : CSF.IMPLICIT_HI = GSF.IMPLICIT_HI. Proof. reflexivity. Qed.
Lemma e_clz : CSF.clz64_mirror = GSF.clz64_mirror.
Proof. unfold CSF.clz64_mirror, GSF.clz64_mirror. rewrite e_not64, e_sub64, e_add64, e_mul64. reflexivity. Qed.

Lemma f128_of_d_same : forall d, CSF.f128_of_d d = GSF.f128_of_d d.
Proof.
  intros d. unfold CSF.f128_of_d, GSF.f128_of_d.
  rewrite e_lo64, e_shl64, e_add64, e_sub64, e_mk128, e_isneg, e_sra63, e_sext32, e_inf, e_impl, e_clz.
  reflexivity.
Qed.

Lemma dexp_of : forall s E M, 0 <= s <= 1 -> 0 <= E < 2048 -> 0 <= M < 2 ^ 52 ->
  GFD.d_exp (s * 2 ^ 63 + E * 2 ^ 52 + M) = E.
Proof.
  intros s E M Hs HE HM. unfold GFD.d_exp.
  rewrite (Z.mod_small (s * 2 ^ 63 + E * 2 ^ 52 + M) (2 ^ 64)) by lia.
  replace (s * 2 ^ 63 + E * 2 ^ 52 + M) with (M + (E + s * 2 ^ 11) * 2 ^ 52) by ring.
  rewrite Z.div_add by lia. rewrite (Z.div_small M) by lia. rewrite Z.add_0_l.
  rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

(** A float widened by [f32_to_f64] is inf, the canonical NaN, or a finite double below 2^128. *)
Lemma f32_dcase : forall b, 0 <= b < 2 ^ 32 -> GNF.dnonfin (f32_to_f64 b) \/ GFF.dflt (f32_to_f64 b).
Proof.
  ltac2:(KReplay.run1z (kr_t_GzPf80 ()) [] "#&'sp%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16g002\S17g003:S18g003_S19O1O1S1:Q17Q18!s%1!sB&;O1S1<!s2%=O1S1>O2S1?O2O2g004DS1@g004dS1Af1Q!t0$5DS1BQ!s%,!sp&C!s,%DO1S1EO2Q1:O2S1FQ10Q1@Q1Af2!tU$!s]+!tR'O1S1GO1S1HO1S1IO2!t|1=!sJ'JO1S1KO2!sw%f3!uK7!s%AJ!sq'L!s/%!s$5S1MO1S1N!t4$g005iS1OQ1Af4Q!uJ&g006PS1P!tT&4Q1NO2S1Q!vM$6jS1RQ10f0Q1QO3S1SeQ1SQ!sT'Q1Af5Q1IO2S1TQ1KO2S1UO2Q!sZ%2Q1UO3S1VeQ1V!sZ06Q!vo-W!sW+4Q1WO3S1XeQ1Xg007DS1Yg007dS1ZO1g008PS1[Q!s3&90S1\Q10!s3%NS1]!s3+lS1^g00:PS1_!s;';;S1`g00;ZS1aQ1ag00<:S1bg00<ZS1c!v?%=ES1d!tx$3O2S1eg00=hS1fQ!s<&!u%$gO4g00>OS1hO7g00>oQ!t6&Q1bO2S1ig00?Qf!uz$Pg00@CS1jg00@cS1kO2S1l!ui$jg00ACf0f2O2Q1kO3dg00Ao!tM%f1O3O4S1mi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q15Q13!tx&nf0i237__arith!sG$3S1oi245heq_s!s8$4i25!s5$e!s5$5i26!s5$m!s5$6O3Q11Q12Q13f2O2S1pQ15f!x,%O2S1qeQ1qQ1OQ!xr$!xW+f5!ya&r!xO+1Q1rO3S1seQ1s!y$3!|7$!yY$t!sW+3Q1tO3S1ueQ1u!sW07!yY/v!sW+5Q1vO3S1weQ1wQ1Y!yB$Q!yJ&Q!yE&Q!y@&Q1^!w~,`Q!y+$Q1bQ!xz$Q1eQ!xe,!tf$xO4Q1hO7Q1iQ1!v;%0!wI%!w@1!sS$yf!sB%3!w%%!vx%!vo0!ve'K!ve%zeQ1zQ1Of6Q1N!vd,6!vd&{!|f/{O3S1|eQ1|!v33!vd,}!|f/}O3S1~eQ1~!sW08!vd-20!sW+6Q20O3S21eQ21!vdnNO2S22!vdJ!sS$3!vdL!sU$4O2S25eQ25g00BNS26!~4%BlS27f5Q16Q!#93%BQ1DO1S28O1S29O2S2!uz$;!sV%CIS2<g00CcS2=Q1j!s<%EOS2>f5!#8D+!sd%?O1S2@O1S2AO2S2B!sV%Q2>f4!#3L$2Cg00ElS2Df0g00FIS2E!#91/2@O1O1S2FO1S2GO1S2H!#8[,B!s+'9!#7~,2IO1S2JO2S2KO2!#91T!s%~!s%4BQ2G!#:?:!s$sS2LO1S2Mn010!s#$20001!wY,5!wY$!s6'Cf0Q2DQ2Df0Q2EQ2Dg00FiS2Ng00GFS2Of4O1!wq'!wQ/;!tB1P!wI%!x/%QO2Q2JO2O2!sz$Nf4Q!x^&9O1Q!sz%!sD%NQ2J!s7-O2!u+2!ti0Q2N!z:%!z/%RO2Q!t91f4!tx-!#@K$2SO1S2T!t%2101!s41S2UO1g00GdS2VQ2UO1O2i271zpB0127g00IMS2Wf4Q2AO2g00IoS2X!#3d'2AO3!{U%!{h%YO2Q!{m%!sK+6!sK&<Q2<!s9%!wI%f!wa-7!|<&Z!uc$7f9Q!}J%[Q!{I$!xB3S2\!sb,8!sb&]!s9'ZQ2[!v^%!s/$!v_&Q2Of7O1Q!ww$!wo57!wo27!wo37!wo?!t7/f8Q!wh77Q!wSG^!~,~!~,f8!~,~!~,3O1S2_!yO%!yL%!v;+2L!sD%`O3!sA,2MO3!w2$11g00JRS2a!sC%g00JkS2bQ2^O1S2cQ2HO3O1Q15Q2c!#I=0!s%/<!t\5d!xo%f1!{@&7!{@$S2eg00LP!tw-\Q!u02\Q!t{/\!t{/Q!tv'Q2bQ2\O1S2f!tq/fQ!tF%Q2W!|5&!|i,!s6$3Q2ZO2Q!{f%!sA+9!sA&!}%3!|n%=!|n&g!|n;h!u83h!u80h!u8+!v'+:!t?$S2iQ26!sJ$7Q2H!#<d%!#:K$jO2S2k!sB$!s}+!t\$>!t\&lf0O2S2m!tJ3m!tJ0m!tJ+!#4Q$!#Af+?!#>I%n!#@\';Q2nO3S2oeS2pQ2o!#A8/@!#Ai,2q!sZ+=Q2qO3S2reS2sQ2r!sZ0A!#Al-!#F'+?Q2tO3S2ueS2vQ2u!z5%LjS2wQ1Zg00MJS2xg00N6S2y!sD%N_S2zQ2zg00O>S2{!yz%|O2S2}g00O]S2~g00PIS30!uo$y!s+${O2S31!s4'z!s%'|O1S32O1S33O1O2O3g00Q2S34!yR%wQ1ZQ2xQ2}!s+'~Q!s}0zQ!tP$2S35Q31O3S36Q!sc%O2S37!sh&!s/+2xQ35!sk,!t_+33O2S38O3!sc&!#Dp&O3!s$%Q!#O&+Q^S39!zS$O2S3:Q!#O&+R<S3;!#E/6g00R`S3<!#EK8!#Eb@g00SDS3=g00SkS3>!s<$9O2S3?!#El%S3@!skA3?Q1fQ1g!sV&O7S3Ag00TNS3BQ1a!u2$U0S3C!tnTg00UTS3D!s1%V7S3E!t?%g00VZS3!#Vx$gg00W=S3GQ28!vq%Q!sN%!#H2$2HO2S3HQ!sT'Q3GQ2IO!x;$IO3O3S3Jg00W[S3K!sY'_O!#Hb'!u,VQ3JQ!sr,`!sr,!s[MM!s[+!s$$8!#J9:i284__x1!~R$8!uW$1Q14Q15f0!#QE&3L!#3`21Q2:O2Q2kO2S3M!#3^13M!#3^-3M!#3^,1000pB1128f0fAf>O2S3N!#KT:Q2Kg00XBS3OQ2HQ2JQ!#3r$!#3D$!~n&!#M_a3=!vO'JO2S3P!#M_C2Q13!sS$!#M\&S3Q!u15S3RO3O6i292M0!vy$9f0O1Q2aQ2i!{6$XkS3S!vr'!v`32!v`%S3T!s7-MO3S3UO2Q3SQ3TQ3U!#6?%!xY$3O3!t5,i2:1bi2;1ri2<1ei2=1nn10212:12;01021112<1112=i2>2b!uA%>!s+$;O3i2?4E255!sx$?!u/+eO1Q2W!#DF%!#;X+8!#;X%]O2Q2>!#;g$2!#;z%2i!#Ev@;!#E:$3VQ2g!#Cx&g!#E1/;!#E1<;!#E11;!#E12;!#E1@!t7,f<!#E1+S3W!x{&X!#E7$;Q2TO2S3YO2S3Z!#E/13[!{c3[!{c0[!#?y;3[O1S3\!#?y,3\Q!#AA3!v?$3S3]Q2W!vL&Q2XQ3]Q3V!w6%<!w6/!#<X&!#@2&!#@547fA!#>T$3^!u~&3^!w70?!w7=?!w72?!w73!s7&O2S3_!#A013`!vG3`!vG0`!vG=`O1S3a!vG/a!vG5>!vG&bQ3S!t3-^!tD3^!tD0^!tD=^O1S3!#FS-3c!#D`&1Yg00YES3dg00YeS3e!#3h$!s-&O2S3f!#4B$!s-$2wQ10fBQ1Y!sE%!#=C$!#=%$ZOg00[>S3gf0f1g00[mS3h!tj$h!#:S$\WS3i!s1%]AQ!#<K%g00]kS3!#Y;%^US3k!sA$!xG$lg00_?S3mQ29!#:m$S3nQ!sk$Q!sN&!}'$oQ!sg$Q3lQ3mQ2J!#?4&Q3oO3S3pQ3ng00_]S3qQ!#e4,`9!si%!xx,DQ27Q2Ng00`jS3rQ2>g00aGS3sf1O:!u~$dQ3d!t{%ah!u5$bP!vJ&!u}$c8!w=$>g00c^S3t!t0:Q!t'$Q3sQ3gf0Q3pO<Q!sSLnO<O4i2@3lm!#fd$@!#gF$O7i2A7fv_lis!#fn$Ai2B8hyp!s8,B!y/'!|@+7Q13Q2jO2S3uO2!}:%3^O3S3veQ3vg00dKS3w!s[,27fB!}0&xQ!sZ+S3y!u5$!z;0!#6p$!#Kq+!s7&!z;$!#Hj%!#J&$13!sc2f0!s^,f0!sY0S3z!#IH+D!#IH$3!#d0+@Q3{O3S3|eS3}Q3!#d30E!#nO$3~!#IK$4!#c]+BQ40O3S41eS42Q41!s]0F!#IK,43!sZ+DQ43O3S44eS45Q44!#=[C!#Eo8g00dgS46!#F3VQ3KQ3H!#AW&6!#eFL2dO2S47!#B9'!#>g<!#4G%!y=$HO3g00eKS48!#A:$!#eg%!wf%!#ef<g00ehS49Q3y!|5$gRS4:fB!xf$3Q!wn%!w=%!vg&0!vj4!#Iw+Q!#Ir8Q3AQ!#H5%!w/:Q!#I6E!#A~'!}<&!#ET-!#ER;!#EJ$S4;!sk$L!#oy+1O2S4<Q12f1!sw-!#Dn/S4=f0fFfCO2!v\;!v?7!z$X!#DtGe!#L\&4>!#l,M7Q1LO1S4?O2S4@!ymI2!xn%O2S4A!y_&4?!y_A!v%m!uTI3I!uAH!u6+2j!u6AO6O6Q3xf0O6i2C1H!s<$C!#Fr-Q2aQ3bO1!#>=0_!#>=2_!#>=/_!#>=<_O1S4B!#7+,4B!#[w'!#A[$10g00i:f@O1Q14eQ14g00i_fA!#Hf&OfAO1!#5L'1!s7'3S4CeQ4C!#74+F!#74$4D!#6U-DO3S4EeQ4E!#6R/G!#YS,4F!#6R-FO3S4GeQ4G!sW0H!#7'-H!sW+FQ4HO3S4IeQ4Ig00jBS4JQ1:Q1>O2S4KQ1n!z$'>O!#sG'?!};'S4L!s/'M!sN'!t0$Ng00jjS4Og00kF!sw%f1!wp$000i2D2Ha!w|$DS4PQ4NQ4O!sf'!{j$Q!~C-DS4Rg00kjS4SQ1AfK!uA$S4T!t:$!s]&4TO2Q4N!sk'!uj$M!uj,!#3<,000Q!so%L!#:n$4U!vf$!so'U!s1+!v|%V!sz0N!sZ&W!sD&X!t$4fM!x6$!#4r%M!st,!xK$Y!st+fO!s9&Z!si1g00l[S4[fN!sn%!zN+1N!#F[$4\O1S4]!x0&O!#@x%1Ng00m<S4^!t#&O2Q4ZO2O3!#9b&O!s?&Q2!$#]+Q1@fP!tV&_!xO%4_!se&!t]+mYS4`!sM&!xq$N!#3~%a!sn$!s7%@fQ!sn&b!ui%4b!sL$!sn-n@S4c!sM&Q4\!uM&4^fR!t%&3!t{'g00nfS4d!s@'!sS+1@fS!s9$fS!uO+3qg00oLS4e!sB&S4feQ4fQ4[Q1AfT!|9,!vj-K!vj&gO1S4h!s<'AfU!xN&i!vu'KQ4^Q4i!$#3%Q1@!s3,!vy-!s;'Q1y!vz/Q1AfV!sx&j!yH&k!w,&k!sl&!yO'`Q!sI&!vp$K!w%&l!w%'K!su&W!su&m!su&n!w4&n!w40Q4cQ!sI&Q4g!w0+Q1AfX!sg&o!t;&!w;+Q4dQ!s<'!sZ+!tC%Y!sZ&p!sD&p!wC-Q4eQ!s?&S4qeQ4q!w?&Z!}5,!w?-!#i?%4rO1S4s!w?,[!~4&t!w?':!w?$t!}u&!w?$!s3'!w?0!s;%Q1n!w?3\!sx&u!#4B%v!w?&v!~p0!w?$!sI%!w-$:!w?&w!w?':!su&]!su&x!su&y!w?&y!w?5!sI%Q4r!w?0^!sg&z!t;&!w?1z!sZ2!tC%_!sZ&{!sD&{!w?3!s?%S4|eQ4|f4Q1Pg011<S4}g011bS4~!#7;&!vB$eS50O1S51!vK3`!#8n,5!sR$5Q5!#6:&f;Q1PQ4}Q!st&!{q&yeO1S53!sq3a!#::,54!sq&4!s\&fB!sq1!#4W$23!sq$5!#4F/b!~'%56!si&!$0~$O2f3Q4OQ4NfJf0f1O2i2E1!#9C$ES57Q4NQ4QpB1!s5$8fKQ!uh%9Q4Lp-0p-0!v|$!#GI3g012CS5:Q10Q!s+%!#j]$2O2S5;f2!#AP&O4S5<f!#A_'O4!#H#B!#KaV3?Q3K!#D{+O6S5=!#Hm+!t6n!#kn$;O2S5>!#g],AO2S5?!#M/+!tIB!#JO;g012aS5@!sE7f4O6S5AO7!t+Z!s|:5O6S5B!umA5>Q1fQ!$9+'!tQ-!#FSF!#o7'5CO8!s$%!#LI@i2F4__x!s4%Fi2G4__p!#k1$Gi2H4__p!sB%H!z_1R!#Ty$13O3Q!#PA&S5D!s?&2!$+#$!#PZ+1Q1pf!|~$1f6Q15f!}&'!#C=$f4!#?N0!s+2128!s+$F!s+$G!s+$Hf0!#@U%d!sl$fc!#<j$dfcfTf\f`faO8!#H{$i2I8__sat26!ux%Ii2J!s8&59!s8$Ji2K2z!$@y$Ki2L2H!sP%Li2M2H6!s2$Mi2N3H1!#O3$N!u/&\O2ei2O3H1!sK%Oi2P3H1!#J3$Pi2Q3H1!#JF$Qi2R3H1!#JY$R!sk%i2S3H1!wW%Si2T3H1!tF%Ti2U2H!tj%Ui2V2H!uB%Vi2W2H7!s2$W!td'X2H!t>%Xi2Y2H!t=%Yi2Z2H!t<%Zi2[2H!u/%[i2\2H!tA%\!s+$L!s+$Ci2]!v2'!uA%]i2^!s8'!t@%^i2_!s8'!t^%_!s+$J!s+$I!s+$!#M'/i2`5heq_k!s5$`O!#P+'!#~Z$!#KE%fA!x0%A!s>%g013ES5E!sF'!#f/%!sa3B!sa$B!sa%B!s>&!s\%B!s\'!#MJ2!#]~'E!#r|%!#j|&3!#gw:C!#gw,f!#NF$2NQ2J!s2%O2O1S5F!#NB,5F!#Y%'!t|0D!t|$D!t|%E!t|0E!t|'g013cf6!$1~&GO1O1S5GO2Q2<Q12f6Q5GO2S5H!t7$Gf6!t]%!sB$7!sB$!s?&7O2Q12f8!sV&If0Q5If!#rD$Cf0!tx&Gf8!tB$4HQ1:Q1If9!#O}+I!#O},9!s7'3S5JeS5KQ5J!#P$+!#J$$S5L!sV+JQ5LO3S5MeS5NQ5M!#OR/O!#C4$5O!#<r%P!s]+LQ5PO3S5QeS5RQ5Q!s]0P!#>A-S!sZ+NQ5SO3S5TeS5UQ5TQ1o!zC5!z:%Q!u-%!t`%!t/%!sY&!#]$V!#72@dQ10!wB&V!#7=/!#7rI!#Yo$IO2Q3=!sc,!#7qB!s[$!xF$0!xn$Q1If1!#zq3>f5!#\~<!}]&5!zy,!wt%W!s4%f9O2S5XO2!y?,J!y?-:!s7'3S5YeS5ZQ5Y!sP&4Z!sL+KQ4ZO3S5[eS5\Q5[!xV3!t?$]!y5&^!s]+MQ5^O3S5_eS5`Q5_!s]0Q!y5/a!sZ+OQ5aO3S5beS5cQ5b!#:a/!$-L%!$/3'}Q36!$-;%!$-9+!y%+!#B[%<f2Q3:!#B7D!#@h@!$'+,1H!t5$3=Q5>!y;3!t&W5>!yJ$!#Ar$!$It%2S5d!t&J!#@^:A!tDBdQ1fQ!$Nc'!t6-5B!#?lF!#?d$!#?\$!#?T62Q5Wf!z#$2f2!s/%1f4Q24O2f6!#>qQf?!#6%%2Q13fOO!{P&f?O2S5efOf5f:fLO7!|2A!s+$L!#6P+n20!#yD'!s-$11000i2a!#4@%aQ5H!$:},D!$Dg%!#9k&S5fQ2jO!$`d$!#:R9J!#qR$5g!~>$!#:=$H!#:=-8!#:=,8O2S5h!#:@&i!#:@-i!#q^7!uz$7O2S5j!tS<5g!u3,8!#;x-jO2O2S5k!td'!tp$!tM,l!tM/l!tM727Q2NfGQ5jO2S5m!#;~&!uA$!tc$nO2S5o!v?;5kf0!t9%p!t9/p!t91!#uB$!t%&Df7Q!s|%q!s|&!#FQ%2j!#f3%7!#5<+G!#5<,7!s7'3S5reS5sQ5!$>#+fL!#;U%!$=w+HQ5tO3S5ueS5vQ5!$]#0M!#5F%w!#5F%xO!#<4,xO3S5yeS5zQ5y!s]0N!#5F-!#ux+LQ5{O3S5|eS5}Q5|!sW$!#:z<!#4S@D!s+$?g014oS5~!s4$PQ3?O3S60O3Q3KQ!$3SC!#:7,!wt%Df0!xD&0!zk%JO3!#:9'<O1!}'A!sl&5q!s^$!v0':!uv'Q1:Q1:O3S61Q61!tA,!y_':O2S6!tD'g015RQ10g0160S63!#EO$6OS64f;g016nS65Q2Jf;!{B$66O2S67Q67Q!sR$Q2JO2g017MS6!uW%0i2b1y!uC$b!s7%Q1!#48$bf0Q64f<Q!sw%<!{}%i2c1f!v?$c!sy%O1S69Q6!#Bd&!sc'Q69O2O6Q!t5'Q69Q66!va%6O6!sh$!#47,!vH$!s0-Q27Q5jQ5oO2S6:g017j!~H$Q5nQ!zz%!zT%!y{%!yMG!#91:@!#9S+@!#vPC6;!t4$4Q4<!#7Z-S6<f0f<f;!#@2B!u2q!#y2E5V!#Sa&6=!#TAK3=Q60!#CEIS6!#=K$2f!#Dj%6?!#\^%!z|%!#yV46@!vJ$!#CVCS6AO5O6!{w&6:Q2jO3Q!#pZ$5h!#5<+H!#5<,8!s7'3S6BeS6CQ6B!#5<+!#m]$S6!#rm+IQ6DO3S6EeS6FQ6!#rp&4XO!#C~,XO3S6GeS6HQ6G!#J52!#5#'6I!sZ+MQ6IO3S6JeS6KQ6J!#IV>!tq%!tK%!t/%!sY%6>Q!vG$=f6!#FwC4!#U+$!#N]&hO2O2!#9,/5Ef9!vD%0Q15fJf0!#9T&f3!#g@%5XO2S6Lg018MQ1:f9!#K@;6;Q!{U$>f=!thD3O6Q15fIQ6LO2g019!#bk&!#<$$J!#=W%!v^$MO2S6N!u$&62O2S6OO2S6PO2S6QQ15Q6P!$27$6Rg019LQ6NQ6OQ!#I#$!#Hc$!#H2$5cQ5!#4{'!|d2!#G8%;!#bN-S6S!|ya!{i%!${Z%2S6T!#Lp/!}-O!#:P%?Q6TO3S6U!}<J!#E`$!ui'2f1!#Mc'3Q2Nf1f!vm$V!}@1!#E@$f0Q5efOf:O3!x;A!w/@!#4jS5C!#6vM!zv%Q!%%z%6W!#6}1f0!#BX/!$'9$!|EG!$8U%7Q6MQ6O!|-'!z[&K!z[&;O2S6!|+$Y!t50!#<P%ZO2S6[!|`,!wK'!u$'!sK$\!#oa$!#I|&5Q27f3f4O2Q27f2f4!#5{+S6]!sF&2f3!sF%!#Z`&15f!su&^!#c#%6^!sR&4f5!sR%3f5!sr,g01:7f3f!x~%4f!#Ie-12!s-%0!#~~&d1m!u7$d!s+$=i2e1p!s1$e!uH,6\Q6]!w@-d!s+$=!s+$ef0Q6ZQ6YQ6X!#7C+K!#7C,;!s7'3S6_eS6`Q6!#Rn&!#{p$!#D<%4_O3S6aeS6bQ6a!#S82IO2S6c!#EO$6d!s]+NQ6dO3S6eeS6fQ6e!s]0R!#7N-g!sZ+PQ6gO3S6heS6iQ6h!{0d5C!{0G6W!y1&!#X53!yv0@!yv%jf7!#?<C!vi%!vM%!ut%!uF,!uI5!#5Db?Q1f!$Y~&gQ6TO3!#5?O6UQ1fQ6T!#51W5f!}f$1:!#??$Q15Q6Vf2!#5/9!}w%@O2S6kfPf6!#59BO!s4%CQ2jf2O6O4Q11Q6QQ6RO2!#OY&D!$R@%!#Rb'6lQ3z!wI?!#ZQ135g01:b!#I;$;K!s-&l!#93%!$bj$6m!#Zr<!zPE!#Cq,!$8{:!#u0VDQ10!#:?+!#u-%PO2O3!s3'!v,$nO3S6o!$COO6oQ1fQ!$CD,!|UH?Q!$CR'!w\%!$R~,S6!#SY$!#r',5Q6!#S`+!}+/f@f9!|qD49!#Wy+M!#kM%7Q6l!#VD%Q6[O2O1Q4:fMQ6lQ6[!y$<4;Q4=f0fRfO!~7`!#4WS6!#{7C!#L{-!$BO[6o!#Se'!xbF!$B9+!#_VD!xd&4<!$$c+!xg%2!xg/q!~u&q!$B[%!#_I4!xa%f?!#A$C!#6VA!#E4?!$$z$3!$H>$!#Q:A!w2\!#7+$6UQ5dO3S6r!w@Ir!$D81S6s!xf+6s!#77Hi2f4__x!#\b$f!v0-!#IX00f1O2!#@C$t!w^&t!|A'!sQ/6Vf3O2S6u!sK&u!sK&!#dH9ff0Q6jQ6kfPf5O4!x5AO6O6i2g2MB!s6$gi2h2K!}0%hi2i2Q!u[%ii2j1P!s1$jQ2EQ5mQ5nO2Q3O!s1%Q6AO3O6!#cA-7O2g01<Jf7O1!s@%5fQ2J!s[&fQ2J!#UG;!$hk6!t}&3O6i2k3K2!tr%k!w%$hi2l2K!$$q$l!#IV$!#CT'101!#f<$0!u@%Ei2m2K!s2%mi2n1!#zg$n!$He-!$hE:!sP$!$h?%i2o2E!#v~$o!$IA']O!$IA1Z!$IA2Z!$IA/Z!$IA<ZO1S6v!#d%,6v!$IA'!#e6&3W!#OZ%!#R,$!#f^4mQ2Ef<!%,B%O1S6x!sw/x!#f58f;!#BI&TO2S6yO2S6z!t/:DQ2l!#gg+=!%-j-!$M3%!tF%{!tF/{!tF73WQ3z!$p:54KQ4MQ4PQ4R!$G-%D!$9[$6|!#a^%!|5$6|!$Gw-43!#510Q4SQ!$[N%!sH&3~O2Q!$GS'4F!sV4!$LN%!#mj%FO2Q!$G3-H!#X|%}!s^3[fG!$D2%!$Fp&H!#;_$Q1NQ4^!s_&O2Q6}!$Fk0!s?%!$Fk2I!t6&~!~Y&~!se&!t='`!sH&Q!$F[1J!s^%7!#RH%70!$>42!sH&!$FV/K!uh&!$>$-!s;'!sN+5tfL!$=l0!#j?&71eQ71Q4[Q!#ir%Q!$F$'4W!u{'!$Ev$W!$2I&4X!$AU1!s@%!$En/!$#7$5Q5P!s\&!us+Q!$#Z%Q!$EN-!#yW$2Q5^!$@x3!#yz%!$E9/!#ME%!$@n1!s<'!$E/1R!#My$7!$Hn%72!$@n1!s?&S73eQ73!$E/%S!$E/,!$Dq-T!{-%74!v:':Q4^Q74!$A5'@!s3,!vB/!s;&!$Dq5U!sx&5!#O4$7!$?q%76!sl&!vW,!sI&Q!$Df4V!sj&7!sj&8!yX&8!vl4!sI&!$Df2W!sg&9!tt&!vv0!s<'!$Df1X!sZ&:!sD%7:!vv3!s?%S7;eQ7;Q!$D>4Y!#Q{,7<!um&<!vh'!$C{4Z!$C{,7=!sV&=!zT'!$C`1[!{F&!$VQ%7>!};&!$C`$57Q58Q!$C7&!uJ$!#LE48Q!#K|>!#Q'D!$B-y?Q3KQ!$Apf!#RtF!$@O,S7?!t9Z!#H2F!#SD&Q!$C50!#OT~10Q2RO2O3Q6nO3S7@!#OIO7@!#OI3!$&AS!z9+!$BP'1!$BP2z!{<+f4O2f5O!$l_,!#=W$4!%#8,7A!#P347A!#P32!s+5!$',1f0Q15f`Q1?O2f`f]fQfUfZf_!$&l/!$>f$!$>r$K!s+$!$?h$M!s+$N!#?`0!tx$V!tx/!$cx-7!$cx&!%\r$O!s+$!#F8$!#E+$!$BF%!s+$S!s+$T!s+$U!s+$V!s+$W!tL-X!s+$Y!s+$Z!s+$[!s+$!$A`/!s+$]!s+$^!s+$!$A<A!#S9,gQ6wO2Q6z!#S&&=Q3WQ6!#AB7;Q4=Q!%3B>!%314!#RkV!}T/!}=\7@!#N/G!{b&@!#X,O1!%7T,!$JR%!#RS01!y5/C!#7^%C!#RS2!#RM&!#qb=!vq9!#8,0g01<n!s-%=W!tm$!%N47M!%Iz12Q35O3Q31!#8g&!%AC+1!%AC62O2!%A@7!#}gN!#7f^!$7r6!#TLb3?!%?G0S!%+%%7D!ySID!#T\1!ySSN!yS27f1Q6yO2S7E!yK&E!#Ss5f0f?f<!yK=!$rW$YQ3Of;Q2T!%=X~2TO!%d6D!uR%T!$tZ?3O6Q3XQ3OQ3WQ2JQ!%=b$!#Rt%o!#RtJ!sT$?!sTKQ2<Q!%dE&Q2Y!%;h+!$xx%7F!~,$;!%Pf8!%_b'!s/&7F!sQ$D!sZ'!%8,,3!%8,<3!%8,1!%L_$!%8,,!s7&!%<>:!t7$7A!%Z:,3!%Z:F7GO1Q2VQ7GO1O2eQ2Ef5Q29O2Q3O!s0$!$&x+7!#EU%!$u]+3Q7HO3S7IeQ7I!#r'/8!#FV-J!sW+5Q7JO3S7KeQ7K!sW09!#G_-!$No+7Q7LO3S7MeQ7M!zln9!zlL9!zlCi2p2H!sg%pi2q2H!#>/$qi2r2H!%t>$r!s+$d!s+$<i2s1!s=%s!z61>!v%&1!vZ/NQ2AO2!sI/f1!wN&O!z[&P!xn$EQ1F!t|$S7Q!zf61!%gZ,Q7!$t8$!zn'PQ7Q!y]&7Q!zn/Q7OO1S7R!zr:Q7O!zs/7R!zo-!s3%!zk:!t4/7N!%b76!t%$!z|FS!z|&S!z|&<Q2=g01>@S7Tf1O1!sE&!s2&O2ei2t2Hb!~}$t!s+$:o").
Qed.

Lemma fpp_f : forall b, 0 <= b < 2 ^ 32 ->
  exists txt r, FPP (CSF.f128_of_d (f32_to_f64 b)) 0 (-1) 0 102 = Some (txt, r) /\ zlength txt <= 62 /\ 0 <= r <= 2100.
Proof.
  intros b Hb. unfold F_fpglue.FPP_gz. rewrite f128_of_d_same.
  destruct (f32_dcase b Hb) as [NF|FI].
  - destruct (GNF.fmt_fp_f_total_nonfin _ NF) as (txt & r & E & L & R).
    exists txt, r. split; [exact E|]. unfold zlength. split; [exact L | exact R].
  - destruct (GFF.fmt_fp_f_total _ FI) as (txt & r & E & L & R).
    exists txt, r. split; [exact E|]. unfold zlength. split; [exact L | exact R].
Qed.

Lemma gvs_f : forall b, 0 <= b < 2 ^ 32 ->
  exists out, gvs_of FPP FMT_F [GaDouble (f32_to_f64 b)] = Some out /\ zlen out <= 62.
Proof.
  intros b Hb. rewrite gvs_concat. unfold FMT_F. cbn [map gz_parg app]. rewrite pp_F, conv_F.
  destruct (fpp_f b Hb) as (txt & r & E & L & R). rewrite E.
  rewrite (proj2 (Z.ltb_ge r 0)) by lia. rewrite (proj2 (Z.ltb_ge INT_MAX r)) by (unfold INT_MAX; lia).
  cbn [orb]. eexists. split; [reflexivity|]. cbn [fst concat app]. rewrite !app_nil_r.
  unfold zlen. unfold zlength in L. exact L.
Qed.

(* ------------------------------------------------------------------------- *)
(* A format with no '%'                                                       *)
(* ------------------------------------------------------------------------- *)

Lemma lit_run_text : forall l, Forall (fun c => c <> 0 /\ c <> 37) l -> lit_run (l ++ [0]) = l.
Proof.
  induction l as [|a l IH]; intros H; [reflexivity|].
  inversion H as [|a' l' [Ha0 Ha37] Hl]; subst. cbn [app lit_run].
  rewrite (proj2 (Z.eqb_neq a 0) Ha0), (proj2 (Z.eqb_neq a 37) Ha37). cbn [orb]. rewrite (IH Hl). reflexivity.
Qed.

Lemma skipn_len_app : forall (l m : list Z), skipn (length l) (l ++ m) = m.
Proof. induction l as [|a l IH]; intros m; [reflexivity|]. cbn [length app skipn]. apply IH. Qed.

(** The pieces of a text: itself, in one piece (none for the empty text). *)
Lemma pp_text : forall F l, Forall (fun c => c <> 0 /\ c <> 37) l -> zlength l <= INT_MAX ->
  printf_pieces_f F (l ++ [0]) [] = Some (match l with [] => [] | _ => [l] end, zlength l).
Proof.
  intros F l H HL. destruct l as [|c0 rest]; [reflexivity|].
  inversion H as [|a' l' [Hc0 Hc37] Hl]; subst.
  unfold printf_pieces_f. rewrite length_app. cbn [length]. rewrite Nat.add_1_r.
  cbn [printf_pieces_loop_f app]. rewrite (proj2 (Z.eqb_neq c0 0) Hc0).
  change (c0 :: rest ++ [0]) with ((c0 :: rest) ++ [0]). rewrite (lit_run_text (c0 :: rest) H).
  rewrite skipn_len_app.
  change ((0 =? 37) && true) with false.
  replace (0 <? zlength (c0 :: rest)) with true by (symmetry; apply Z.ltb_lt; unfold zlength; cbn [length]; lia).
  rewrite (proj2 (Z.ltb_ge (INT_MAX - 0) (zlength (c0 :: rest)))) by lia.
  cbn [printf_pieces_loop_f]. rewrite Z.add_0_l. reflexivity.
Qed.

Lemma upto_nul_text : forall l, Forall (fun c => c <> 37) l -> Forall (fun c => c <> 0 /\ c <> 37) (upto_nul l)
  /\ (length (upto_nul l) <= length l)%nat.
Proof.
  induction l as [|a l IH]; intros H; [split; [constructor | cbn; lia]|].
  inversion H as [|a' l' Ha Hl]; subst. cbn [upto_nul]. destruct (Z.eqb_spec a 0) as [A0|A0].
  - split; [constructor | cbn; lia].
  - destruct (IH Hl) as [F L]. split; [constructor; [split; assumption | exact F] | cbn [length]; lia].
Qed.

Lemma no_percent_ok : forall l, Forall (fun c => c <> 37) (no_percent l) /\ length (no_percent l) = length l.
Proof.
  intros l. unfold no_percent. split; [| apply length_map].
  apply Forall_map, Forall_forall. intros x _. destruct (Z.eqb_spec x 37); lia.
Qed.

Lemma gvs_text : forall s, zlen s <= 16 -> exists out, gvs_of FPP (upto_nul (no_percent s)) [] = Some out /\ zlen out <= 16.
Proof.
  intros s Hs. destruct (no_percent_ok s) as [NP NL]. destruct (upto_nul_text _ NP) as [UF UL].
  rewrite gvs_concat. cbn [map]. rewrite (pp_text FPP _ UF) by (unfold INT_MAX, zlen, zlength in *; lia).
  eexists. split; [reflexivity|]. cbn [fst].
  destruct (upto_nul (no_percent s)) as [|c0 rest] eqn:EU; cbn [concat]; [unfold zlen; cbn; lia|].
  rewrite app_nil_r. unfold zlen in *. lia.
Qed.

(** printf's first pass accepts a format with no '%' (its first literal run ends at a NUL). *)
Lemma lit_run_len : forall l, Forall (fun c => c <> 37) l -> (length (lit_run (l ++ [0%Z])) <= length l)%nat
  /\ exists r, skipn (length (lit_run (l ++ [0]))) (l ++ [0]) = 0 :: r.
Proof.
  induction l as [|a l IH]; intros H; [split; [cbn; lia | exists []; reflexivity]|].
  inversion H as [|a' l' Ha Hl]; subst. cbn [app lit_run]. rewrite (proj2 (Z.eqb_neq a 37) Ha), orb_false_r.
  destruct (Z.eqb_spec a 0) as [A0|A0].
  - subst a. split; [cbn; lia | exists (l ++ [0]); reflexivity].
  - destruct (IH Hl) as [L [r E]]. split; [cbn [length]; lia | exists r; exact E].
Qed.

Lemma pass1_ok_nopct : forall fmt, Forall (fun c => c <> 37) fmt -> zlength fmt <= INT_MAX ->
  pass1_ok (fmt ++ [0]) = true.
Proof.
  intros fmt H HL. destruct (lit_run_len fmt H) as [L [r E]]. unfold pass1_ok. rewrite E.
  rewrite (proj2 (Z.leb_le (zlength (lit_run (fmt ++ [0]))) INT_MAX)) by (unfold zlength in *; lia).
  reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The two statements                                                         *)
(* ------------------------------------------------------------------------- *)

(** The harness's five gzprintf texts exist at the model's vsnprintf (case 11's premise beside [pf80]). *)
Definition pfsome (vsnprintf : list Z -> list gz_arg -> option (list Z)) : Prop :=
  (forall v, in_int v -> exists out, vsnprintf FMT_D [GaInt v] = Some out)
  /\ (forall b, 0 <= b < 2 ^ 32 -> exists out, vsnprintf FMT_F [GaDouble (f32_to_f64 b)] = Some out)
  /\ (forall c, 0 <= c < 256 -> exists out, vsnprintf FMT_C [GaInt c] = Some out)
  /\ (forall s, zlen s <= 16 -> exists out, vsnprintf FMT_S [GaStr s] = Some out)
  /\ (forall s, zlen s <= 16 -> exists out, vsnprintf (upto_nul (no_percent s)) [] = Some out).

Theorem pfsome_gvs : pfsome (gvs_of FPP).
Proof.
  split; [intros v _; destruct (gvs_d v) as (out & E & _); exists out; exact E|].
  split; [intros b Hb; destruct (gvs_f b Hb) as (out & E & _); exists out; exact E|].
  split; [intros c _; destruct (gvs_c c) as (out & E & _); exists out; exact E|].
  split; [intros s Hs; destruct (gvs_s s Hs) as (out & E & _); exists out; exact E|].
  intros s Hs; destruct (gvs_text s Hs) as (out & E & _); exists out; exact E.
Qed.

Theorem pf80_gvs : pf80 (gvs_of FPP).
Proof.
  split; [intros v out _ E; destruct (gvs_d v) as (o & E' & L); rewrite E in E'; injection E' as <-; lia|].
  split; [intros b out Hb E; destruct (gvs_f b Hb) as (o & E' & L); rewrite E in E'; injection E' as <-; lia|].
  split; [intros c out _ E; destruct (gvs_c c) as (o & E' & L); rewrite E in E'; injection E' as <-; lia|].
  split; [intros s out Hs E; destruct (gvs_s s Hs) as (o & E' & L); rewrite E in E'; injection E' as <-; lia|].
  intros s out Hs E; destruct (gvs_text s Hs) as (o & E' & L); rewrite E in E'; injection E' as <-; lia.
Qed.
