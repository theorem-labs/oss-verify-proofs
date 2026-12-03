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
  intros b Hb. unfold f32_to_f64. cbv zeta.
  set (s := Z.shiftr b 31 mod 2). set (e := Z.shiftr b 23 mod 256). set (m := b mod 8388608).
  assert (Hs : 0 <= s < 2) by (unfold s; apply Z.mod_pos_bound; lia).
  assert (He : 0 <= e < 256) by (unfold e; apply Z.mod_pos_bound; lia).
  assert (Hm : 0 <= m < 8388608) by (unfold m; apply Z.mod_pos_bound; lia).
  rewrite (Z.shiftl_mul_pow2 s 63) by lia.
  unfold GNF.dnonfin, GFF.dflt, GFD.dfin, GNF.D_PINF, GNF.D_NINF, GNF.D_QNAN.
  destruct (Z.eqb_spec e 255) as [E255|E255].
  - left. destruct (Z.eqb_spec m 0) as [M0|M0].
    + rewrite (Z.shiftl_mul_pow2 2047 52) by lia. lia.
    + right; right. reflexivity.
  - destruct (Z.eqb_spec e 0) as [E0|E0].
    + destruct (Z.eqb_spec m 0) as [M0|M0].
      * right. replace (s * 2 ^ 63) with (s * 2 ^ 63 + 0 * 2 ^ 52 + 0) by ring.
        rewrite dexp_of by lia. lia.
      * right. set (k := Z.log2 m).
        assert (K0 : 0 <= k) by (unfold k; apply Z.log2_nonneg).
        destruct (Z.log2_spec m ltac:(lia)) as [K1 K2]. fold k in K1, K2.
        assert (K22 : k <= 22).
        { destruct (Z.le_gt_cases k 22) as [H|H]; [exact H|].
          assert (2 ^ 23 <= 2 ^ k) by (apply Z.pow_le_mono_r; lia). lia. }
        rewrite (Z.shiftl_mul_pow2 (k - 149 + 1023) 52) by lia.
        rewrite (Z.shiftl_1_l k). rewrite (Z.shiftl_mul_pow2 (m - 2 ^ k) (52 - k)) by lia.
        assert (P : 2 ^ k * 2 ^ (52 - k) = 2 ^ 52) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
        assert (Q0 : 0 < 2 ^ (52 - k)) by (apply Z.pow_pos_nonneg; lia).
        rewrite Z.pow_succ_r in K2 by lia.
        assert (MB : 0 <= (m - 2 ^ k) * 2 ^ (52 - k) < 2 ^ 52).
        { split; [apply Z.mul_nonneg_nonneg; lia|]. rewrite <- P. apply Z.mul_lt_mono_pos_r; lia. }
        rewrite dexp_of by lia. lia.
    + right. rewrite (Z.shiftl_mul_pow2 (e - 127 + 1023) 52) by lia. rewrite (Z.shiftl_mul_pow2 m 29) by lia.
      rewrite dexp_of by lia. lia.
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
