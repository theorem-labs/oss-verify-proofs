(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require PrintfFormats.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC3 Require Import GzPrintf GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require SoftFloat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Spec Require SoftFloat FmtFp FmtFpDig FmtFpF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P Require FmtFp_factsNF.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzPf80 () := KReplay.lz_vm "##a`I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!sD@2!sD=8positive03!tK>t!sgG2!sg<3pow!shG1C!v978eq_ind_r!t-=add!sC=mul!w982eq!w8>6modulo!s}=divK!s}19Datatypes4list01I!sF<prod00I4!t'&;setoid_ring<Ring_polynom5PExpr!yJ4!t830!tXB2C!t87:!uI%Ring>Zr!s9$_lemma1!sU88!tg$tac@!sP$subst_niterK!u>K5!sPL4!sPL7!sPL9!sPL!{r=4to_NK!ye74True!}?/!z%2!x|>bool!x2?!sF$!w[9!u40>mk_monpol_list!zz=sub!sC=opp!sC=eq!s`=7quotrem!{=E3Mon!{eG3Pol00!uoE3Peq!sLE:norm!zv%!#3o76!#3o$!uV<9mod_small!sI<>pow_pos_nonnegI!y?=!#4$<:pow!sf9!y%,:comparison!sp>7!sL%e!w/+9micromega:ZM!s1';!s\%Proof00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'!xf,!su35eKind!|^=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing!#4$%1!stD3Op203!spE2K!v>A!t8J5!sm<6option02!tZE7!#@,=N!#:<,!w+4B!vY&C!{$@CZ!sT$Checker_sound!sXA=!sX0C!{<<4f!~o?7mod_add!|B@!y~G7!wRI1!#3V75Fals!#3W>7add_0_!#4d<9div!#5/A7div!ua:!#3Q:2!uKD5Psatz06!sOK!{9=3nat!sEC1!t5K5!sOK7!v+N1!sRN3!yg@!~ZF!sIF5C;9OSSVerify6!tF$s4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only7PlainE04GzC36GzPf803GFD5d_ex!#?/<6shift!#II<=mod_pos_b!~':9SatDivModCZ_mod!#;x%!#<g>2or00!um~3GNF7dnonfin!uoB!|w=4log2!wb~3GFF4dfl!#DL<8eqb_spec!#<O;7reflect00!#A~73notC:!u8h4GzFP4Spec8FmtFpDig!yo%K!xO;!#6mF3!sJF6!v><?!x0%_mul_pow2!tY<2!u{j!x577dexp_of!tt<;log2!{t&!#8G<!sK$spec!#8G@modK!#EaF2!xeo3Lib9LiaTuning9zify_done!|I=suc!u?=;le_gt_cases!#3}<pow_le_mono_r!#6DD4!#WX;transC5!#A,'!#@}%6IntDef!#Xb$!sE?add!sE?sub!tI87f_equa!#>&=pow_ad!#YE>:pow_succ_r!{B83and01!se<Amul!#740!sQAlt!w5%pos!w98!#<i74!wb>3Pol!#^PA!#U7<:!~<&1_lC9!{3h3GzH;GzioHarness:f32_to_f64".
Local Open Scope Z_scope.

Module CSF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common.SoftFloat.
Module GSF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Spec.SoftFloat.
Module GF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Spec.FmtFp.
Module GFD := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Spec.FmtFpDig.
Module GFF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Spec.FmtFpF.
Module GNF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P.FmtFp_factsNF.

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
  ltac2:(KReplay.run1z (kr_t_GzPf80 ()) [] "##cRp%1p%2p'2g0000S10Q!s%$g000NS11g000iS12g001ES13f2O2S14Q12f!s:$cS15g002AS16O1O!sD$7Q11Q14g002fS18f2Q!sJ$3BS19Q!s%B6O1!s$,S1:!s3/;O1S1<!t2%=!t2%Q18!tV$3gS1>Q15!sj,S1?!s6'9g004DS1@!s4$@!t30S1AO1S1BO2S1C!t%%Dg004iS1E!u}%5GS1FQ1Fg005dS1Gf5Q1>Q!t+&@!s%1!t#0HO1S1IO2S1JO2Q1Gf4Q1CO2S1KO2f3O2S1L!t0%6AS1M!s1&[S1Ng007;S1Of0!sW$!t=4!vE,S1PO1S1QO2S1RO2S1Sf5O3i201zpB0120g007XS1Tg0088S1Ug008XS1VQ10O1Q!s-&O2S1WO1g009BS1XQ!s3'bS1YQ10f4Q!s-%5!s-&6Q1T!s_%3O3O3Q1X!s4$g00:Bg00;1S1Zf0f1g00;`S1[!uQ%<JS1\!ys$6O2S1]g00=4S1^!s9$[!s+$!sE%!uU&2S1_Q!sE&!s?%@!s?+`g00=^S1a!t%%>H!sF$?O2S1bg00?2S1cQ1Q!tp,a!sG$bQ1cQ1BO1O3S1dO3O3S1e!tK'!s+%!t>%`!sX1I!so%!sD'_Q!sc%Q1]O3S1fg00?Pg00?lS1gg00@FS1hg00@fS1iO2S1jQ1MQ!s9$AF!sh$3!x<$6O1Q1FQ1Gg00B7S1kg00BTS1lg00C1S1mg00CNS1nf1O:!w+$U!s%$0g00CoO2g00DW!x0&!wE$E?!t+$mg00EeS1o!t:7Q1kQ1lQ1mQ1nQ1Zf0Q1eO<Q!sSLfO<O4i213lmppB2121Q1iO3dO7i227fv_list!s?$2i238hyp!s8,3!u~$0Q1Ff3!t+$Ff4Q!|`%RO2O2!{U$O2Q1LO3S1peQ1pg00FR!sZ&4!sZ&5Q1Gf6!sZ&S1q!s]&S1r!sO$!t1%Sf6O3!{k%Q!~%$!uH$O!};+sQ1qO2!sW-Nf0!sy$!s^,S1t!sa'3!sO/Q1Ff!t_$6Q1Gf7!tW&O2!se2!sb'qQ!sn,N!ub&!su+f0!sW,g00FnS1u!sJ$g00GQS1v!~Y$BO2S1wQ18!tX$!{N$xQ12!s4$BO2!s?'CO2pB1000S1y!s/'z!sN'!s\${g00H9S1|g00HUS1}!t,%f1!tR$000i242Ha!t^$4S1~Q1{Q1|!si'!t-+pB1124S20Q!to&QO2S21Q!td,Q!td,R!td+2!s/+3!t#'!tO%Q!tO,!tI&24!tI1R!tI35f1Q!||$I9g00I_!uZ'O2Q1xeS26O1S27Q22f4Q!s3%8Q1y!w>$Tg00J@S29O1Q1XQ29!|K$JlS2:Q10f1O2S2;g00KJS2<!#51&KhS2=g00LLS2>!s;'M7S2?g00MVS2@Q2@g00N6S2Ag00NVS2BQ!sQ&Q2?Q!sG$Q!sB$O:S2C!sB;^S2D!~B%PIS2!z=&O2S2Fg00PlS2Gg00QSS2!#5K$6O2S2IO4g00R6S2JO7S2KQ!t,9Q!t$$Q2Ig00RVS2LQ!t-&<O2S2MO4Q2JO7O7g00S=S2NQ2@O1Q!u=9Q!t4EQ2Lg00S_S2O!s7$!t:%?O2S2Pg00TBS2QQ1PO1O3S2R!tL+O8g00T`!t%,AO2S2Sg00UBf0f2Q!#6N,V4f0f!xb$iO3dg00V`!vO%f1O3O4S2Ti254__ffpB2125i268__varma!#4l$6i275__wi!#4P$7i284__x1!zE$8!sr$1!zB%f0O2S2UQ18f!vP%O2!sB,!yJ$VQ18f1!~m&!zl-8f0f<f9O2i297__arith!t<$9i2:6__sat3!s6$:i2;!s6%1!s6$;i2<!s6%0!s6$<!s<'=!s<%2!s6$=!sb%O3Q1NQ1q!tN$g00W?f5f6Q1RQ1wQ1zQ1~Q20Q21Q23Q24Q25Q!|,$Q!{~&TQ!{v2W`S2!#9T$Q!{l,X>S2X!xc9!xz@Rg00XbS2YQ2F!xW'6Q2SQ2T!w_%!wS%!wJ%!#6g&RQ13O3g00YIS2Z!vo%f!v$%9!uj%!v-%!v:/!v004O6Q1F!~x$q!v2$YfQ1qO1O6Q1sg00Z!#Br$!v?17!#3,'!v00Q2;!u~'Q2=!ub9!|7^Q!|2&PQ2QQ1A!{z%[!{z+S2\Q!}F+\O8!vY;!zu0!zk+!#<D%1Q!za+C!za68f5O2!v|-!vv0O3O6Q1OQ1r!sc$g00Zjf4!z,$!v^8!v[3!y`1Q!y[X[Q!yVQC!yV$Q!yQ8!uS1!y?'F!#?@%!#I#%5!vG&f4O2f0O6i2>1H!sY$>!|z$L!#Hi,:O1S2]O2S2^O2Q1uQ1LQ2^!v90!#;r%IO2!#;o,I!#;o+J!#;o+_!s/%!#;l0I!#;l2!#;i0J!#;i0!t=&2]!t=/!s4%!t=$2^!t=,`!t=62]!t=@!se,!t=&27Q2`Q28Q2_f7Q26O1!|W'!s%%YQ29g00[KS2ag00\7S2b!#;-$\`S2c!s1%]IS2dQ!s%-g00]hS2e!#L^%2fO1S2gO1S2hO2S2iQ!sk'^GS2j!s1%_0S2k!tB$5Q!#Q$D!s%};!#Ot+!s$kS2lO1O2Q!vN$Q2fO2O3!uy%Q!ut$Q!uoM!sp$!s$9!t-+dQ!w@$!t3$!s8%eO2S2m!#Mm$g00_YS2nO2!xL+`ES2o!t_'!sj+h!sz%mO3Q!sD,mQ2iO3Q2a!s7-!sX%g!t?%n!#G|&!#3R$!#Py&!#:=%a1!sR$:Q10f2O2f1!s2&3O2O4!#7PZ!#4,?FQ2GQ!#BT%!#QA'2p!#4=%!scBpQ2LQ!#7w,!#7t+!tpz!#SL'2q!tpIq!tp$M!tpd!#;4EG!#D:&!#Pz$!wx%!tC2!uv[g00aOS2r!s7$r!~o%b2S2s!tK'!#<V-H!ym&!sD&qQ2[!s6%pO3S2t!vWIt!#=U3:!s}$!#FN+O8!#=HBi2?4__x2!s4$?i2@4__x!#O}$@Q!#6B+DQ1=Q!#_F%!#8C$!#:S&!#8N$Q1KO2f5O2S2u!#87$2uQ2^!#>'/!s+/128!s+$?!s+$@f0f=f>f?f:f;f<O!tp%9i2A!#EE$!u-%A!s+$!#BYAi2B!sZ%4!s6$B!s`%!#?'$!#^%%bUQ1LO1f4O3ei2C2HM!ue$Ci2D2HE!s2$Di2E2Hs!s2$Ei2F1!sI%Fi2G1!sH%Gi2H1!sG%Ho").
Qed.

(** A float widened by [f32_to_f64] is inf, the canonical NaN, or a finite double below 2^128. *)
Lemma f32_dcase : forall b, 0 <= b < 2 ^ 32 -> GNF.dnonfin (f32_to_f64 b) \/ GFF.dflt (f32_to_f64 b).
Proof.
  ltac2:(KReplay.run1z (kr_t_GzPf80 ()) [] "#';%p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000NS11g000iS12g001ES13f0O2S14g002fS15f0g003gS16g001cS17g003BS18g002AS19O1O1S1:Q17Q18!s%1!sB&;O1S1<!s2%=O1S1>O2S1?O2O2g006[S1@g00d:S1Af1Q!t0$4DS1BQ!s%,!sp&C!s,%DO1S1EO2Q1:O2S1FQ10Q1@Q1Af2!tU$!s]+!tR,GO1S1HO1S1IO1S1JO2!u#1=O1!sO%KO1S1LO2!sz%f3!uN7!s%AK!sq'M!s/%!s$5S1NO1S1O!t4$g00dZS1PQ1Af4Q!uM&g00?lS1Q!tT&4Q1OO2S1R!vP%AS1SQ10f0Q1RO3S1TeQ1TQ!sT'Q1Af5Q1JO2S1UQ1LO2S1VO2Q!sZ%2Q1VO3S1WeQ1W!sZ06Q!vr-X!sW+4Q1XO3S1YeQ1Yg00GQS1ZQ1:Q!x5%[Q15Q13!s]&\Q12!s4$>O2!s?'?O2pB1!z4$]!s/'^!sN'!s\$_g00H9S1`g00HUS1a!t,%f1O3pB0000i202HapB0120S1bQ1_Q1`!si'?O2S1c!t$%pB1!sI$dg00eAS1eQ1Af9!uO$S1f!t=$!s]'fO2!sn$!s4%!ux$;!sO&g!sO$!u,'!s+%Q!sr%:!vw&h!vw$!sd'h!s1,!w5$i!s}0<!sZ&j!sD$!s}4f;!xL$!sY%f;!sq,!xa$k!sq+f=!s9$!sf1f4Q1Qg00I9S1lg00I_!vu'O2Q1\eS1mO1S1nQ1]g007XS1og00J@S1pO1g009BS1qQ!s3&W`S1rQ10!s3$KJS1s!s3'O:S1tg00LLS1u!s;'M7S1vg00MVS1wQ1wg00N6S1xg00O^S1y!{C%PIS1z!y|$3O2S1{g00RVS1|Q!s<&!xp$}O4g00R6S1~O7g00T`Q!t6&Q1xO2S20g00UBf!z~$Qg00@FS21g00@fS22O2S23Q1SQ!s9$V4f0f2O2Q22O3dg00V`!tM%f1O3O4S24i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1\f0i247__arith!s<$4S25i256__sat4!s9$5i26!s6%0!s6$6i27!s6%1!s6$7i28!s6%2!s6$8i29!s6%3!s6$9!sl':5heq_s!s5$:i2;!s5$e!s5$;i2<!s5$m!s5$<O3Q11!yQ&!u~$6Q15f!}|%O2S27eQ27Q1PQ!~i$!~N+f5!yu%28!~F+1Q28O3S29eQ29!~w3JO2!{A%2:!sW+3Q2:O3S2;eQ2;!sW07!#3P,2<!sW+5Q2<O3S2=eQ2=Q1[Q1^Q1bQ1d!|j,EO2S2>!}^/2>!}^5<!sO&?!}^=;!}&%2@!}^/2@O2Q!}S2=!sO&A!}S:<!}S/!uB$!}H->!}H6Q!|{$Q1o!|d$Q!|l&Q!|g&Q!|b&Q1t!{H,vQ!|N$Q1xQ!|D$Q1{Q!|/,!w=$BO4Q1~O7Q20Q2!z,%!yk%2!zb'5!#4,'2Cf!z?%!zU&!zK%!zA%!z7%!z,/!y|%!ys%!yj/!y`+!v5$S2DeQ2DQ1Pf6Q1O!y_,6!y_&E!xU+2Q2EO3S2FeQ2F!y-3!y_,G!sW+4Q2GO3S2HeQ2H!sW08!y_/I!sW+6Q2IO3S2JeQ2J!y_4g!#85/g!yU5=!s|,!yR6j!#8$/j!yH5>!u<,!yE5=!yE/=!yE2?!vJ&K!yH~10!t3&L!yHJ!sS$M!yHp!sy$NO2S2OeQ2Og004iS2P!#8^$5dS2Qf5Q16Q!#Dd%BQ1DO1S2RO1S2SO2S2TO2S2U!sV%f2S2Vg00fLS2WQ21!s<%C1S2Xf5!#Cu+!sd%YO1S2ZO1S2[O2S2\!sV%Q2Xf4!#9v$2]g005GS2^f0g00h3S2_!#Db/2ZO1O1S2`O1S2aO1S2b!#D1,B!s+'!#E,$2c!#CW%2dO1S2eO2S2fO2!#DbT!s%~!s%4BQ2a!#Ep:!s$sS2gO1S2hn010!s#$20001!w\,5!w\$!s6']f0Q2^Q2^f0Q2_Q2^g00B7S2ig00hSS2jf4O1!wt'!wT/;!tB1k!wI%!x2%lO2Q2eO2O2!sz$if4Q!xa&9O1Q!sz%!sD%iQ2e!s7-O2!u+3!ti/Q2i!z=%!z2%mO2Q!t91f4!tx-!#L#$2nO1S2o!t%2101!s41S2!#Bm$i1S2qQ2pO1O2i2=1zpB012=g00jUS2rf4Q2[O2g00k7S2s!#6K+[O3!{X%!{k%tO2Q!{p%!sK+6!sK&VQ2V!s9%!wI%f!wa-7!|?&u!uc$Qf9Q!}M%vQ!{I$!xB3S2w!sb,8!sb&x!s9'uQ2v!v^%!s/$!v_&Q2jf7O1Q!ww$!wo57!wo27!wo37!wo?!t7/f8Q!wh77Q!wSGy!~,~!~,f8!~,~!~,3O1S2z!yO%!yL&!v;'2g!sD%{O3!sA,2hO3!w2$11g00kZS2|!sC%g00l3S2}Q2yO1S2~Q2bO3O1Q15Q2~!#Tq0!s%/<!t\430!xo%f1!{@&7!{@$S31g00mS!tw-wQ!u02wQ!t{/w!t{/Q!tv'Q2}Q2wO1S32!tq-32Q!tF%Q2r!|5&!|i,!s6$3Q2uO2Q!{f%!sA+9!sA&!}%4!|n$=!|n%33!|n:34!u8234!u8/34!u8+!v'+:!t?$S35Q2P!t?$QQ2b!#<g%2eO2S36O2S37!sB$!td+!t\$>!t\&8f0O2S39!tJ39!tJ09!tJ+!#4Q$!#CK%2K!#C9';Q2KO3S3:eS3;Q3:!#Cm/@!#DF,3!#JN+=Q3<O3S3=eS3>Q3=!sZ0A!#DI,3?!sZ+?Q3?O3S3@eS3AQ3@Q!#WR$!ud%BQ!#WG'!s7%C!#A;%!u~%D!#Bm$S3E!s/'F!#Vh&a!sk%!#W8+!#W2%3G!#W2/36!#C`,!sF$H!tO'SO2!tL-SO2S3I!tL&2T!#Xp'3J!#DA&!tF/S!tF3!tC0!se,!tC%!#Mp5H!#MG$3K!#GA-3!wd$!#GA0J!#GA?AfI!#MD$3L!ws&M!sr'LO!#GN3K!sR&N!sR&OO2S3P!s{/S3QQ1efJ!#D`$3R!#G]%!s\$S!#G`/L!sI&T!td1S3U!#Gc$f7Q1mO1S3VQ3Jf:!s3&WQ3Ep-0!yK$0!#3}$9bS3XQ1pg00`ES3Yg00\`S3Z!sD%]IS3[Q3[g00]hS3\!#3j$]O2S3^g00[KS3_g00\7S3`!{_$Z!s+$\O2S3a!s4'[!s%-]O1S3bO1S3cO1S3dO1O2O3g00_YS3!#9~$!t]$Q3YQ3^!s+'_Q!t,0[Q!tX$2S3fQ3aO3Q!s`%O2S3g!se'g!sn-f!sh-!td+dO2S3h!sc+!#K4&O3!s$%Q!#[L+a1S3i!v-%JlS3jQ10f!t;$kf1Q!s@$!#Ka&f3Q!sE%3O2S3lO4O4Q!#[z+KhS3m!#Ky8!#L8=g00QSS3n!t5$9O2S3og00XbS3pQ!s<&CO2!#LJ%g00S=S3qQ1wO1Q!t<9g00NVS3r!tXTQ1{g00PlS3sQ3o!t@&S3t!s[A3oQ1|Q1}!sV&O7S3uQ!tpAQ!tkYQ3s!v0'!#i^%2S3v!tv+wg00mmS3x!sk7f5O6S3yO7!ti'g00nQS3z!wvWaOS3{!s1%b2S3|!u}%g00S_S3}!to$}g00TBS3~Q2R!z3%Q!sN%!#Qh$2bO2S40Q!sT'Q3~Q2dO1O3S4!sT$S42Q3p!sT'z!xo+Q!u$VQ!sr0{!sr,!s[Mh!s[+!s$$8O8O8!#Sn:i2>4__x1pB012>i2?4__x!#;n$?i2@4__x3!s4$@i2A4__p!sP%A!#4g-!#:{%0f2!#`~-1O2S43Q15f1!#fp'!sB'3O2S44f5O2!#=p2!#9#$Q37O2S45!#=n145!#=n-45!#=n,!#6t+!#9c,>!s+$?!s+$@!s+$Af0Q15fO!#k^$46!#8[%O!#9x$47!#=H$48fOfMf=fJfNO!#Va$4i2B8!#dL$6!ve%Bi2C!s8'!vk%Ci2D!s8'!#WW$Di2E!s8&5!#WW$Ei2F!s8'!t$%Fi2G!s8'!#Wo$Gi2H!s8'!#W{$H!st'I!t-'!x3%I!tF'J!s>'!#f&$J!tp%!s+$!#XY/Q2fg00o5S49Q2bQ2eQ!#@~$!#@P$!#?z%!#=73D!v=&:!v=&;!#;A%4:!#=:4F!sR&<!sR&=!#;Z14>!s{&E!#<o$4?!#<o$4@!s{'?!#=C4G!#Ba,4A!sx3BQ1efF!#<r$4C!yy&FO2S4D!#==/H!sI&!tn$F!sj1G!#]}i3s!}<'eO2S4H!#]}B3!#d<'S4!x<%D!s+$E!s+$F!s+$G!s+$H!sD-!#]u1O6i2K2M!#B]$Kf0O1Q2|Q35O1g00o^S4J!|r'h!#K-2h!|`$S4K!s7-hO3S4LO2Q4JQ4KQ4!#k_&2hO2O3O3!t5,i2L1bi2M1ri2N1ei2O1nn10212L12M01021112N1112Oi2P2b!ub%P!s+$MO3i2Q4E255!sx$Q!u/+1O1Q2r!#TV%!#Kh+8!#Kh%xO2Q2X!#Kw$2!#L2%35!#V-@;!#UJ$4MQ33!#T0%33!#UA/;!#UA<;!#UA1;!#UA2;!#UA?!t7-f<!#UA+S4N!y<&O!#UG$;Q2oO2S4PO2S4Q!#U?14R!#5c2R!#5c/R!#P1;4RO1S4S!#P1,4SQ!#QQ3!v?$3S4TQ2r!vL&Q2sQ4TQ4M!w6%<!w6/!#Lr&!#PB&!w@5QfA!#Nd$4U!u~&4U!w70?!w7=?!w72?!w73!s7&O2S4V!#Q@14W!vG3W!vG0W!vG=WO1S4X!vG/X!vG5>!vG&YQ4J!t3-U!tD3U!tD0U!tD=UO1S4Z!tD/Z!#Tp&1og0088S4[g008XS4\!#4%$!s-&O2S4]!#4[$!s-$3XQ10fBQ1o!sE%!#G^$!#Fn$:Bg00;1S4^f0f1g00;`S4_!tj$_!#AT$=4S4`!s1%<JQ!#F_%g00=^S4a!s>%>HS4b!sA$:O2S4cg00?2S4dQ2S!#An$S4eQ!sk$Q!sN&!}'$fQ!sg$Q4cQ4dQ2e!#IO&Q4fO3S4gQ4eg00?PS4hQ!#{q,A!$/a$3!xx,^Q2QQ2ig00BTS4iQ2Xg00CNS4jf1O:!u~$[Q4[!#kK%o!u5$DW!vJ&!u}$E?!w=$Xg00EeS4k!t0:Q!t'$Q4jQ4^f0Q4gO<Q!sSLeO<O4i2R3lm!#}I$R!#~'$O7i2S7fv_lis!#}S$Si2T8hyp!s8,T!y/'!|@+QQ!#UY&4lO2!}:%4UO3S4meQ4mg00FRS4n!s[,2QfB!}0&oQ!sZ+S4p!u5$!z;0!#6p$!#]t+!s7%!z;%!#Xz%!#Z:$13!sc2f0!s^,f0!sY0S4q!#w#+D!#<b%rO!#XR&@Q4rO3S4seS4tQ4s!#Y-+!#>I'u!sS+BQ4uO3S4veS4wQ4v!sS&4=!sH+DQ4=O3S4xeS4yQ4x!#@M5I!#?y%z!zu&{!#?P&z!#@M4K!sR&|!#Vd5S4}!sx&J!#@J%~!u#%50!sx'~!#@J4L!sR%51!#w:5S52Q1efK!vC%53!#@J%KO2S54!#@J/M!sI&5!sg36!#@GI!#O+8g00X>S57!#OHXpQ40!#K0&6!#xPL30O2S58!#Kj'!#xR<!#6r%Q13!z+$g00YIS59!ur%!#^\&!z9$!#A|&i2U!$-3$!#xV$U!s+$!#xt:!sD%!#B'/g00bUS5:Q4pO1g0108S5;fB!wL$3Q!zo%!zH%!z+54{Q4}Q50Q52Q53Q!wa,0!wd4!#W?$1O2S5<!wi,!#T-9!#TP,!#T98!#ULE!#En'!#4k%!#P1-!#P';!#O{$S5=!~[&14!~L%!#O5+43Q12f1!s|-!#`{->S5>f0fLfIO!sx%4!w[Y!w>[!{yX!#IYG{!#Wo&5?!$%0M7Q1MO1S5@O2S5A!{fI!~_%3O2S5B!{X&5@!{X/!vql3BQ3FQ3GQ3H!#6C2!#5e%S5!#Mt%Q4|!#694M!#69$5D!#6965EQ1eQ!#5[%S5F!s`&51!#6/4N!#OS,5G!sn3HQ1e!#5d'I!#6/%MO!$-I0O!sF&JO2S5K!sg1L!y4&3VQ3E!y:[!xeI41!xRH5BQ3D!#4q-V!#4q$!x=%V!xOGi2W!sZ%!#Vd$W!s`-!#P:06O6Q4of0O6i2X1!#Pb$X!#O9-Q2|Q4YO1!#F\0V!#F\2V!#F\/V!#F\<VO1S5M!#?K,5M!#tN'!#Iz$10g011[f@O1Q14eQ14g012@fA!#Q,&jfAO1O!$=`,!s7%3S5NeQ5N!#?S+!#UZ%5O!#>~,5OO3S5PeQ5P!#>{&A!#>{-AO3S5QeQ5Q!#?o+!#nH%S5R!sP+FQ5RO3S5SeQ5S!|,05CQ5EQ5FQ5HQ5IQ5Lg012cS5TfN!$6+$!v,+1OQ13O3O1S5U!s}&O!#Ds%1Og007;S5V!zz&O2Q5JO2O3!#;2&P!s?$!tr$lg013DO2S5WQ2MeS5X!#_^$5K!v~$J!sg'4hg013jS5YfP!v8&ZeQ5ZQ5TQ1AfQ!#@#%[!$8a$!tu,L!tu+\!s9'AfR!sT&]!u$'LQ5VQ5]!#@d%Q1@!s3'S5^!u/0!s>%Q5WQ2CeS5_!#a[,Q5^O2!u'$^!sn'4hQ5YQ1AfS!~e/`eQ5`!u-&T!#3n%a!#s5$!u-,:!u-+b!u-,U!sT&c!u-':!u-$c!#:c'@!s3'S5d!u-2c!sT$WQ1\eS5e!u-0dO2S5f!u1$d!sq'!u1+V!tB&!$=B$S5heQ5hf0Q1`Q1_f>f0f1O2i2Y1!$O[$YS5iQ1_Q1cpB1!s5$jf?!#s'$5kQ1]p-0!#eE,!#?02iQ10!s+'kf2!#4p&O4f!#4|'!#o_+!#?J:!#D0V3oQ3p!#;Q+O6S5l!#mbB!t6X!#m\$;O2S5m!#i],[O2S5n!#EV+!#o,X3tQ!#nC94O6S5o!#nC+!t#Sy!uMA5mQ1|Q!$Fy'!t6-!#9PE!#rP+5p!#lO$!#CLB!#lA$!#l'$i2Z4__p!#Nn$Z!yu1S!#OC$13O3Q!#H8&S5q!s?&2!$6Y$!#HQ+1Q26f4O2Q11f6Q15f4!~o+5Q13f4!#kc9!#ki6A!s+$Zf!#Md%fXO2S5rQ15fWQ1OO2fXfWfHfPfTfUO!#;K$!ue%!#dC$Hi2[2z!$Qv$!$ZV%fSO2ei2\2H!#<$$\i2]2H!#;j$]i2^2H!#<-$^i2_2H!ss%_i2`2H!#jf$`i2a2H!vf%ai2b2H!vx%bi2c2H!#=F$c!#<2$!s+$!#f4Mi2d5heq_k!s5$dO!#p+'!$-~$!#;:%fA!vh$fA!s>%g015NS5s!sF'!#^C%!sa3B!sa$B!sa%B!s>&!s\%B!s\'!#=?2!#V:'E!#q8$!#c8'3!#`3+S5t!#`60C!#`6,f!#>>$2iQ2e!s2%O2O1S5u!#>:-u!#Nm'!u#0D!u#$D!u#%E!u#0E!u#'g015lf6!$:M&HO1O1S5vO!#sI$2f6Q5vO2S5w!t7$vf6!t]%!sB$7!sB$!s?&7O2Q12f8!sV&xf0Q5xf!#j[$Xf0!tx&vf8!tB$6QQ1:Q1Jf9!#?u+I!#?u,9!s7'3S5yeS5zQ5y!#?x+!#>A$S5{!sV+JQ5{O3S5|eS5}Q5|!$2U/O!#;:-~!sZ+LQ5~O3S60eS61Q60!sZ0P!$31,62!sZ+NQ62O3S63eS64Q63!#Xf5S!#:E$65!sc&6!#:{%65O2Q1_Q5f!#G`/67!s^&T!#>I$68!tw%69!s^'8O!#IC3V!sR&:!#XL66;Q1efU!vB%6<!~U&UO!#IC0!~[%!sa3=!$4%&^fB!#Q5+S6>O2S6?!$4;,^fC!sF/@O!$f9'!z<%^fD!#Qu-!t63A!$4[0^fE!st/B!$6236C!$f>0!t3$6B!t#0!sN$D!u7%fDO2S6E!u#+fE!to1fF!tb5!$7_/fG!tR5G!tR5fGO2S6H!tT3If1!#?P$6JQ4D!tG&!sM,S6KQ1n!vi,G!us/L!vi5H!sF/MO2S6N!sq,OQ3WQ1]Q25i2e7!$aq$!#6N$!$a4$!#K|$!#78$!#Qu4!#LB%i2f!#LX$!#8O$fi2g!s6%!sX%gi2h!t%&!#7E$h!t/-!#7#/!#6v$Q!}g%!}A%!|k%!|=566Q67Q69Q6;Q6<Q6=Q6?Q6AQ6CQ6DQ6EQ6FQ6GQ6IQ6JQ!vP%!uc+!#C95!#[9D!#>@@zQ10!#4k$6P!#>K/!#?$I!#W3$JO2Q!$2Z-!#?#B!s[$5Q5vf0O!$<S$Jf1!#[50f0fJfA!#[2/!xHN!s+$!$i+$g!s+$!x%BO5!#9:+!#3k$Q!{Q&9O2S6RO2!#7X+J!#7X,:!s7'3S6SeS6TQ6S!sP&5J!sL+KQ5JO3S6UeS6VQ6U!#6r2!#7N'6W!sZ+MQ6WO3S6XeS6YQ6X!sZ0Q!#6l%Z!#6l%[!s]+OQ6[O3S6\eS6]Q6\!#7Q2!#LX%S6!$s^&5aO!#Yt05!$r26S6_!#5z%!t{%!$tl'J!}n+6Q!}T,`!s/%!#5E/!xQ$!$Bz<!se,!$Bz&eQ1AfW!wU&a!v?&b!sU'a!#8n4Y!vh,!u43cQ1efX!#8k%dQ5r!#8d/Z!#8d7e!uh&6BO2S6f!#8U/F!#4J-g!#4j16!tO6h!v&06M!#6f4i!v,1N!#6\2j!#82%GO2S6k!#82+H!#821I!tK5l!#82/!wN4S6m!#825!w=$n!tT3oQ6J!tG&I!xi,!sM+S6p!#82/J!#;U-!#8/2K!vc/q!u,,S6rf9Q1mO1Q6`f=!#9J%s!#Qt3!s%$!$CS%!$D71cO2S6t!s:1bO2S6uQ3^!$<C$eO!$Ca,!#Ra7!$CB&2!#k%%4O2O4!$C`'3lf4!#Rs+!#RuD!#QN@!$=e,1I!t`$!$@B'2!uC$v!#7>2!t5W6v!$AA,!y_$w!s}J!#QO:!#RM86O6S6!tZCwQ1|Q!$kC'!tQ]w!tT;7O6!#:fJ!#o<$6P!#Rh&6y!#RhS@i2i4__x4!s4$i!#R|$!#Rt6!s%%2Q6Qf3O2Q12f4!s/%!#RT+!#_Z$!$@1'4O2S6zf8!sT&Q5v!~@1!s+2!$?S6i!#Rt25fbQ1?O!$q7&^O!#;E%fNO2S6{f^fbfNfDfIf[faO!#;y$4i2j!#AG%!#R2$j!#<J,!#=-_i2k!t#&!v}%k!t,-!#=E5!s+$c!#M|+n20!$1/'!s-$11000i2l1o!sQ$lQ5w!$Zx,^!$db%!#QB'6|Q36O!%48$!#R%9J!$%=$6}f0!#Qi'H!#Qi-8O!#Qi+8O2S6~O!#Ql$7!$$m,Q70!$%I7!w@$7O2S71!tS<6}!u3,8!$4\,36O2O2S7!td+!tp$!tM,3!tM/3!tM72QQ2ifGQ71O2S74!#7H&!uA$!tc$5O2S7!v?<72f0!t9%7!t9/7!t91!$,,$!#8K'7Q!s|%8!s|&!#[r%36!#mW%!$^X'jfG!#BO,7!s7'3S79eS7:Q7!#SS&3T!sL+HQ3TO3S7;eS7<Q7!%&R0M!#BO,7!$+'+JQ7=O3S7>eS7?Q7>!sZ0N!#BO$7@!#At$7!#le+LQ7AO3S7BeS7CQ7B!#BO2!#C&&7D!#=p&ZO!#BO0!#S:%!#=K17!#u;$!#i}%7!#u;']O!#A-0!#S@%!sd3GQ1efS!#A#$7H!~C&SO!#Rl0U!#A-67I!#Rl+@!#=U-S7J!#A:/A!#=r;6>!s|5K!#A70@!#?k37L!#RK6@O!#RK27M!#A?%BO2S7N!#A?+C!tT1fD!tS5O!#A?/E!tR5P!#A?5!xg$!#Et1S7R!#A?+D!tG+!sM,S7S!#A?+6B!v?3g!tj,S7T!#OEG!#:^@{!s+$og0178S7UQ10Q4HQ3oO3S7VO3Q3pQ!$IwC!#:q$!}D+!$wi%!~d$!#vc%eO3!#N\'HO!sc%4i2m!#7b$3!s7%mi2n!s7%!%%O%ni2o!s7&!tD%oi2p!s7&!#9>$p!s='q!s=&!#91$q!se'r!s=&!#eP$ri2s!s7&!#Tg$si2t!s7&!#9p$ti2u!tb&!#Th$u!th%!s+$!#Th6!ug%78!uY$!~X'!%7#'Q1:Q1:O3S7WQ7W!v<,!#5z&!~>$X!v?&g017!$>4$189S7Y!#eA$8XS7Zf;g0197S7[Q2ef;!|c%\O2S7]Q7]Q!sR$Q2eO2g019VS7^!tJ$0i2v1y!w>$vQ!#?#&!s5%f0Q7Zf<Q!sw%<!#8@$i2w1f!x:$w!sy%O1S7_Q7_!uN'!sc&Q7_O2O6Q!t5'Q7_Q7\!x\%6O6!sh$!#<R,!vH$!s0-Q2QQ71Q76O2S7`g01:3Q1:f7Q75Q!#7=$!#6y$!#6K$!#5r47DQ7EQ7FQ7GQ7HQ7IQ7JQ7KQ7LQ7MQ7NQ7OQ7PQ!|w%!|\%!|8J!#Dn:t!#E8+t!$3oC7a!t4$4Q43!#B7-S7bf0fHfGO!#W@-!yo%n!s+$!#?X$p!s2-q!sD-r!s+$!%?W$!$BD$!zYC!vj~!vj]6y!#shK3sQ7V!#[^IS7c!s\$2f!#]'%7d!#9f&!|w$!$7{47e!wU$A!wU~!wU0S7fO5O6!#37&`Q36O3!#V#&~!#@B+H!#@B,8!s7'3S7geS7hQ7g!#[k&5!sL+IQ55O3S7ieS7jQ7i!sH'!%=T+KQ5GO3S7keS7lQ7k!sH&4!%E0+MQ48O3S7meS7nQ7m!$6F;6^Q6_!#YY%U!#YY$7o!#?Q%p!w9&7o!#?Q2a!#?Q7q!#>n&!wi$B!#5+$r!#>i,!s>$CO2S7s!#;N1!sA%DO2S7t!t#5u!#jM0!sR$EO2S7v!#=O4w!#>{57!yX$x!#=P2yQ6dQ6eQ6fQ6hQ6iQ6jQ6kQ6lQ6mQ!#X/$!#Wl$6rf8!#V{$7z!uB0KO2S7{!uB8!v`$|!#=t-}Q6sQ1]f@!sq&~Q3EQ25i2x!#:@%!#;2$xi2y!s7&!#;Z$y!zS-!{1`i2z!t#&!|2%z!t,%i2{!s=&!|C%{!s+$x!s+$!#467!zu$!zY%!z=%!yyG7pQ7qQ7rQ7uQ7wQ!wCOQ7zQ!v\'Q!vU%7cQ!~O$OfH!~O0!u+%!vPl!s+$z!sz-!v:BO4!#Cd0~O2O2!#L_/5sf9!~p%0Q15fJf0O!#M-%f3!$2h%6RO2S80g01:VQ1:f9!#me;!$AS=!$3E%!#JK&cO!$AP3W!#L8$81!#K;5Q1eQ!#v\%!#F8&:O!#e=3X!#36$8!%Hg8!~i$!~G%!~_'7t!#GG+x!sV3!~@4FO2S83!#gR?!vr%83O2S84!~=1Q1efY!$;2$!#Hk$YO!#Lb0[!#Lb5!#7f&g!u+%6O!tk7^fI!#c6,85!tpG5!#L+2!#L%%HO2S86!t:$p!#3-%87!#Kb/K!#59388!#Kb5KO2S89!#5818:Q6JQ3S!w:&!sF,S8;!#K[,q!#4o2^fL!#z\6Q!#5T'7|!#5J7M!sT0!}f0aQ7bf0fPfO!}f~!}fU3O6Q15fIQ80O2g01;:!#8-&QQ2ifJ!v|&:O2S8<O2S8=!#9I&XO2S8>O2S8?O2S8@Q15Q8?!$^R$8Ag01;UQ8=Q8>Q!#rj$!#rN$!#qx$!#qG$!}t?!$=;%8B!}w'!%SZ5X!%3?:S8CQ6bQ6c!};'tO2S8D!}>-v!x,+8!$5b1S8E!}A6GO2S8F!zH5!#~Q5Q8!}n$!#~R28IQ1e!#pn%S8!#S7&Z!}J2\!#W-68K!#8g4f5!#<3$8L!wv'!tv$JO!#W$27{!#<q,8M!#Fi%6sQ3E!#L[%!$@J9k!$@8-S8N!#lD`v!#{\/!#GYOUQ!#he%vO3S8O!#GgI!s+$?!uY'2f1!#|O'3Q2if1f2O2S8P!wl0!#gS%f0Q6{f^fIO!#?f$4!|^-!|p%!}6%!}Zk!#?J6!|BS8BQ!{[+8DQ8EQ8GQ8IQ8JQ!yU7Q8LQ!x{6!#LlS5p!#PXM!#>1$Q!%x>%8Q!#P_1f0!#6J/NO2O2fE!#6+/!wJ~!wJ5O4!#@G%2QQ8<Q8>O!#@C%!#5r%K!#5r%;O2S8RO2S8S!u70!#W|$8TO2S8U!#@u+!zQ'!v&'!sK$VQ11Q15f2f1!}v%2Qf3f4O2Q2Qf2f4!}z/W!sF&2f3!sF%!$={&15f!su&X!#9x%8X!sR&!%1L%Qf3f!#<x,g01<@f3f!|+%4f!#mT-12!s-%0!%ud&|1m!u7$|!s+$Oi2}1p!s1$}!uH,8VQ8W!xB-|!s+$O!s+$}f0Q8TQ8SQ8R!#P++K!#P+,;!s7'3S8YeS8ZQ8Y!#hJ'!$S3&8!$'h+LQ8[O3S8\eS8]Q8\!#hv+!$SD%S8^!sS+NQ8^O3S8_eS8`Q8_!#iK/R!$=D,8a!sZ+PQ8aO3S8beS8cQ8b!#:P>!#Du%S8!#TV&81!#:P4Y!#:P<e!sk$!#kS%8f!sk'!xF$!#EL0Z!$'c;8g!#;7&vO2S8h!#;7+83!#;7+H!s\3i!#;75HO2S8j!#;74k!#;76j!#Cc2S8lQ1e!#E8%S8m!#;4%[!#;41]!#;47nQ86Q87Q88Q!#CF$8;Q8LQ7}!#4]o5p!#4]F8Q!}\&!$6R3!~I0!u<$S8ofF!#4]~!#4]@Q!|>%!{p%!{I%!zsA8dQ8eQ8fQ8gQ8hQ8iQ8kQ8lQ8mQ!wJN!wM5!#>iboQ1|!%C0&}Q3vO3!#>tO8O!sf$v!#>fW5f0!#Q;$f!#r&'8Pf2!#>d9!#8N$!{I$pf_fE!#>n~!#>n@O!#Y1$XQ36f2O6O4Q11Q8@Q8AO2!#zy&^!%5K%!#~&'8qQ4q!yM~!yM:!$+/+!$3x16ug01<kS8r!#mK$=T!s-%>5!#Pz'sQ3aO3S8t!$3~<!z=E!#f1,!#j?E!$0QR5oO7S8!$xlC!$_ZW{Q10!#G7+!$_X%kO2O3!s3'!xF$vO3S8w!$~HO8wQ1|Q!$~=,!$]TR!xD,7dQ43Q11Q44!$\r%!#gJ%5tQ2b!$]>/5Q5t!$%R'!#8R+!|{5!s+$!%I]%cQ1?O2fcfOfHfNfbO!#vZ$!#6q~!#6q:5:!$/=+M!$Z@%QQ8q!$,`%Q8UO2O1Q5;fMQ8qQ8U!#7K~!#7K95=Q5>f0faf^!#:;~!#:;~!#:;[!#r+^!~yF!%$8[8!$>k'!}KGA!}K0!#@CD!}7+!#RL%^Q2if2!#8G-x!#:y%x!%$D%!},5!#h%$fN!#Ra~!#RaA!#@^~!#@^?!#Xa?3lO!$EwC!%_B]|!xf$O!$E0&!&'|%2O3S8y!yJIy!%$r1S8z!zp+8z!$BeN!v--!yb+QQ2i!$v$$!#Px$!#rZ%8{!#5I&!sQ/8Pf3O2S8!#d[%8!$>Z$!#B'6!s+$@f0Q8oQ8pf_fDO!tq%!#B&~!#B&:6O6i2~2M!%Y`$~i302K!vC$30i312Q0!s2$1i321P!s1$2Q2_Q74Q75O2Q49!s1%Q7fO3O6!$@g-7O2g01>Sf7O1!s@%6|Q2e!s[%!s1$!$$r~!{O$!%W5%!v#%!#~VwO3O6i333K!yo%3!yo$30i342K1!s2$4!#_s$!#Vk'101!$EB$0!$3i$Yi352K!w+%5i361k!s1$!$@^&Kf0O1!%W6:!sg$!%W0%i372E0!tA$7!%/k'T!%/k2Q!%/k2Q!%/k/Q!%/k<QO1S8}!$C/,8}!%/k'!$D<&4N!#j0%~!|V&!$Cx139Q2_f<!&+C%O1S9!$Fb-9!$Fb72Qf;!#Q5&oO2S91O2S9!$HB<38!$Fm+=!&,k,!}C%!$EH%9!$F[-9!$F[74NQ4q!%b9A4;Q4>Q4@Q4BQ4CQ4GQ5TfG!#t5$!%0-'H!#Ai$Q1OQ5V!%`O%O2Q4E!%0%0H!sG$!%/m%4FQ15Q4E!sS+hQ5YfI!#V`$94eQ94Q5TQ!%I3%Q!%/K'3N!t;'LQ5VQ!%xh%O2Q3O!%,-0!s@$Q!%//&3PQ15Q3O!sT'!%+t$!%;0&95eQ95Q5TQ!%;^%Q!%-['7@!t>':Q5VQ!$Ff%O2Q7A!t>1!s@$Q!%-?0!$G4$5Q7A!s\'!tF%!%i9&96eQ96!%-2$5iQ5jQ!%,a&Q!#Mh8tQ!#MA`!%+jyoQ3pQ!%+Tg!#VIE!%'S,S9!$XjC!#Nx~!#Nx2mO2O3Q8vO3S98!#NmO98!#Nm7!#NoX!%+v'1!%+v12DQ11Q6zf5!#O,-!#3O$4!%cy,99!#O?499!#O?>!#OE=T!#OE$TfQfEfIfNfS!%qc&!s+$!%,+%!s+$[!#5F0!tf$M!tf/:!#5&-:!t_&!$ny$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!%+yY!#P'+33Q8~O2Q92!#Ot&=Q4NQ92!#6JS!%Fb$!#O8&GfD!#O8/!#[J$!&LqM!tNZ!#MpW!}0/!#GE[98!#G&G!|+&!#MN-!#tHE!%Rh,L!#FI1!yp$1!yp/;!#7O$9;!#MX2!#MR$FfC!wat!%O0><!$4[-4<O!#n8,5R!}:1!$?J&oO!&8'-oO2S9<!#m9%9!#id'S9=!s\'!#m9-o!$1i?9!#jK00Q3MQ3QQ3RQ3Uf3!$nM$9=Q3VQ1]Q!&5G&!$fU/!#:e0g00^G!s-%_!sH%!&FZ7N!&BH12Q3^O3!&4++!&3t,a!&3t0!s/%hQ8rQ10Q8sQ6t!%iA%!&4#4!#Oz7!$o,&3!$o,N!s=;w!#:AB!|7F!&Y@+!$&HM!$o%'O8O8!tS`!#=w$!$oycy!#=uG!$o^f6xO!#4Nf!&3N&!&2s0n!%pT%9>!#4lH>!#Tp1!$pOT!#=x%B!$pA643Q1kQ6z!~r1!#>>$f!{G$1f5Q2N!#5W$6z!%<H$!#U++f4!~?$S9?!#5Y%?!#U+2!#>#B!&1'%!s+$Zf0Q46Q54Q5JfOfKf4f?fHfNO9!#6<,!$oM$W!#60,!#6H@!$p7:!#6`/!%Y'$PQ49f;Q2o!#;RZ!#;O1!&,0\o!&7{+!xV:Q9<!&cybO6Q4OQ49Q4N!&2ED!uj;!#VB%!tMX!#Tr$!#T>$!#TrF!{&$Q!sTKQ2VQ!&eG&Q2t!&+W+!%eC%9!#N[$U!&Qe8!&`a'!s/&9@!sQ$^!sZ'!&$t,3!&$t<3!&$t13O!&$t1!s7&!&[H:!t7$99!&[9,3!&[9F9AO1Q2qQ9AO1O2eQ2_f5!&O$$49!s0$!$/p+7!#S;%BO!$-g&3Q9BO3S9CeQ9C!$/@/8!$rA,9D!sW+5Q9DO3S9EeQ9E!sW-!'$=$S9F!sP+7Q9FO3S9GeQ9G!#@F2!&ud%!#3b&?O!$/X3>!$/X:!se$A!$Mx-2AO!$/R3?!$/R:Q1e!&u`%!$,r%>O!$,r0@!$LL7!~RrS!~RE3I!~Rei382HmpB2138i392He!s2$9i3:2Hs!s2$!sZ%|!s+$Ni3;1!s=%;!|`1X!vu&1!y+/HQ2[O2!sI/f1!yx&I!},&J!{@$_Q1F!&VE$9K!}861!&k',Q9HQ!&k+,9JQ9K!|/&9K!}@/Q9IO1S9L!}D:Q9I!}E/9L!}A-!s3%!}=:!t4/9H!&e`6!t%$!}NFM!}N&M!}N&VQ2Wg01?7S9Nf1O1!sE&!s2&O2ei3<2HbpB013<pB012Lo").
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
