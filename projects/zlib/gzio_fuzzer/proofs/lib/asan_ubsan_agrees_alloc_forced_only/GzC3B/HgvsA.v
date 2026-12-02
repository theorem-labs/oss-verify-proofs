(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/cjson/cjson_read_fuzzer/proofs/lib/P/F_vsnprintf.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 206 of its 251 lines of code are new or changed and 1356 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/GzC3A/HgvsA.v of this fuzz target, with its module paths and module names changed; 1 of its 251 lines of code is new or changed and 1 line of the source is left out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.P Require F_printf_snfp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC3A Require Import PiecesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC3A Require FpAppA PCountA FpCountFA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC3B Require IVsnHK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require IcptSnB.
Import ListNotations.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib.ITree.Exc.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module PSF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.P.F_printf_snfp.

(* ------------------------------------------------------------------------- *)
(* The printf model into a string sink                                      *)
(* ------------------------------------------------------------------------- *)

Lemma mbind_run : forall {A B} (m : @M (list Z) A) (f : A -> @M (list Z) B) s a s',
  m s = Ret (Ok (a, s')) -> mbind m f s = f a s'.
Proof. intros A B m f s a s' E. unfold mbind. rewrite E. reflexivity. Qed.

Lemma zl_app : forall (a b : list Z), zlength (a ++ b) = zlength a + zlength b.
Proof. intros a b. unfold zlength. rewrite length_app. lia. Qed.

(* lengths of appended outputs: concat distributed, then lia over the list lengths *)
Ltac zlsolve :=
  rewrite ?concat_app in *; cbn [app concat] in *; rewrite ?concat_app in *; cbn [app concat] in *;
  unfold zlength in *; rewrite ?length_app in *; cbn [length] in *; lia.

(* two outputs equal up to concat and association *)
Ltac outeq :=
  rewrite ?concat_app; cbn [app concat]; rewrite ?concat_app; cbn [app concat]; rewrite ?app_nil_r, <- ?app_assoc;
  reflexivity.

Section Run.
Variable OUT : list Z -> @M (list Z) unit.
Variable OUTFP : Z -> Z -> Z -> Z -> Z -> @M (list Z) Z.
(** the sink appends while there is room, and runs fmt_fp from its output (GzFPA's [OUT_sn] / [OUTFP_sn] after
    their [mget], so that each is an unfolding) *)
Hypothesis OUT_eq : forall bs s, OUT bs s = (if zlength s + zlength bs <=? 80 then mput (s ++ bs) else munr) s.
Hypothesis OUTFP_eq : forall y w p fl t s, OUTFP y w p fl t s =
  (match FmtFp.fmt_fp s y w p fl t with
   | Some (o1, r) => if zlength o1 <=? 80 then mbind (mput o1) (fun _ => mret r) else munr
   | None => munr
   end) s.

Lemma out_run : forall bs s, zlength s + zlength bs <= 80 -> OUT bs s = Ret (Ok (tt, s ++ bs)).
Proof. intros bs s H. rewrite OUT_eq. rewrite (proj2 (Z.leb_le _ _) H). reflexivity. Qed.

Lemma outfp_run : forall y w p fl t s, OUTFP y w p fl t s =
  match FmtFp.fmt_fp s y w p fl t with
  | Some (o1, r) => if zlength o1 <=? 80 then Ret (Ok (r, o1)) else Ret Unr
  | None => Ret Unr
  end.
Proof.
  intros y w p fl t s. rewrite OUTFP_eq.
  destruct (FmtFp.fmt_fp s y w p fl t) as [[o1 r]|]; [destruct (zlength o1 <=? 80)|]; reflexivity.
Qed.

Lemma mpad_run : forall c w l fl pp s, pad_pieces c w l fl = Some pp -> zlength s + zlength (concat pp) <= 80 ->
  mpad OUT c w l fl s = Ret (Ok (tt, s ++ concat pp)).
Proof.
  intros c w l fl pp s P H. unfold mpad, pad_pieces in *.
  destruct (negb (Z.land fl (Z.lor LEFT_ADJ ZERO_PAD) =? 0) || (w <=? l)).
  - injection P as <-. cbn [concat]. rewrite app_nil_r. reflexivity.
  - destruct (256 <=? w - l); [discriminate|]. injection P as <-. cbn [concat] in *. rewrite app_nil_r in *.
    exact (out_run _ _ H).
Qed.

(* one step of a run: a pad or an output at the front of a bind *)
Ltac step_run :=
  lazymatch goal with
  | |- mbind (mpad OUT ?c ?w ?l ?fl) ?k ?s = _ =>
      lazymatch goal with H : pad_pieces c w l fl = Some ?pp |- _ =>
        rewrite (mbind_run (mpad OUT c w l fl) k s tt (s ++ concat pp) (mpad_run c w l fl pp s H ltac:(zlsolve)))
      end
  | |- mbind (OUT ?bs) ?k ?s = _ => rewrite (mbind_run (OUT bs) k s tt (s ++ bs) (out_run bs s ltac:(zlsolve)))
  end; cbv beta.

Lemma tail_run : forall cnt fl w p prefix body ps r s, tail_pieces cnt fl w p prefix body = Some (ps, r) ->
  zlength s + zlength (concat ps) <= 80 -> conv_tail OUT cnt fl w p prefix body s = Ret (Ok (r, s ++ concat ps)).
Proof.
  intros cnt fl w p prefix body ps r s T Hroom. unfold conv_tail, tail_pieces in *. cbv zeta in *.
  destruct (INT_MAX - zlength prefix <? Z.max p (zlength body)); [discriminate|].
  destruct (INT_MAX - cnt <? Z.max w (zlength prefix + Z.max p (zlength body))); [discriminate|].
  destruct (pad_pieces 32 _ _ fl) as [p1|] eqn:P1; [|discriminate].
  destruct (pad_pieces 48 _ _ (Z.lxor fl ZERO_PAD)) as [p2|] eqn:P2; [|discriminate].
  destruct (pad_pieces 48 _ _ 0) as [p3|] eqn:P3; [|discriminate].
  destruct (pad_pieces 32 _ _ (Z.lxor fl LEFT_ADJ)) as [p4|] eqn:P4; [|discriminate].
  injection T as <- <-.
  do 6 step_run.
  unfold mret. outeq.
Qed.

Lemma int_run : forall cnt fl w p xp argi prefix body ps r s, int_pieces cnt fl w p xp argi prefix body = Some (ps, r) ->
  zlength s + zlength (concat ps) <= 80 -> conv_int OUT cnt fl w p xp argi prefix body s = Ret (Ok (r, s ++ concat ps)).
Proof.
  intros cnt fl w p xp argi prefix body ps r s T H. unfold conv_int, int_pieces in *.
  destruct (xp && (p <? 0)); [discriminate|]. cbv zeta in *.
  destruct ((argi =? 0) && (p =? 0)); exact (tail_run _ _ _ _ _ _ _ _ _ T H).
Qed.

Lemma conv_run : forall cnt d a ps r s, conv_pieces_f FPP_gz cnt d a = Some (ps, r) ->
  zlength s + zlength (concat ps) <= 80 -> conv OUT OUTFP cnt d a s = Ret (Ok (r, s ++ concat ps)).
Proof.
  intros cnt d a ps r s T H. unfold conv, conv_pieces_f in *. cbv zeta in *.
  destruct a as [str| |i|u|u|dd|v].
  - destruct (negb (d_ty d =? T_PTR)); [discriminate|].
    destruct ((d_p d <? 0) && (INT_MAX <=? zlength str)); [discriminate|].
    exact (tail_run _ _ _ _ _ _ _ _ _ T H).
  - destruct (negb (d_ty d =? T_PTR)); [discriminate|].
    destruct ((d_p d <? 0) && (INT_MAX <=? zlength NULLSTR)); [discriminate|].
    exact (tail_run _ _ _ _ _ _ _ _ _ T H).
  - destruct (negb (d_ty d =? T_INT)); [discriminate|].
    destruct (d_t d =? 99); [exact (tail_run _ _ _ _ _ _ _ _ _ T H)|].
    destruct (INTMAX_MAX <? i mod 2 ^ 64);
      [|destruct (negb (Z.land _ MARK_POS =? 0)); [|destruct (negb (Z.land _ PAD_POS =? 0))]];
      exact (int_run _ _ _ _ _ _ _ _ _ _ _ T H).
  - destruct (negb (d_ty d =? T_UINT)); [discriminate|].
    destruct (d_t d =? 117); exact (int_run _ _ _ _ _ _ _ _ _ _ _ T H).
  - destruct (negb (d_ty d =? T_SIZET)); [discriminate|].
    destruct (d_t d =? 117); [exact (int_run _ _ _ _ _ _ _ _ _ _ _ T H)| discriminate].
  - destruct (negb (d_ty d =? T_DBL)); [discriminate|].
    destruct (d_xp d && (d_p d <? 0)); [discriminate|].
    destruct ((1 <? d_w d) || (2 ^ 20 <=? d_p d)); [discriminate|].
    unfold FPP_gz in T.
    destruct (FmtFp.fmt_fp [] (SoftFloat.f128_of_d dd) (d_w d) (d_p d) _ (d_t d)) as [[out q]|] eqn:EF; [|discriminate].
    destruct ((q <? 0) || (INT_MAX - cnt <? q)) eqn:G; [discriminate|].
    injection T as <- <-. cbn [concat] in H |- *. rewrite app_nil_r in H |- *.
    unfold mbind at 1. rewrite outfp_run. rewrite FpAppA.fmt_fp_app0, EF. cbn [FpAppA.oapp].
    rewrite (proj2 (Z.leb_le (zlength (s ++ out)) 80) ltac:(rewrite zl_app; exact H)). cbn [ebind bind fst snd].
    rewrite G. reflexivity.
  - destruct (negb (d_ty d =? T_LLONG)); [discriminate|].
    destruct (INTMAX_MAX <? v mod 2 ^ 64);
      [|destruct (negb (Z.land _ MARK_POS =? 0)); [|destruct (negb (Z.land _ PAD_POS =? 0))]];
      exact (int_run _ _ _ _ _ _ _ _ _ _ _ T H).
Qed.

Lemma printf_loop_run : forall fuel s args cnt ps r o, printf_pieces_loop_f FPP_gz fuel s args cnt = Some (ps, r) ->
  zlength o + zlength (concat ps) <= 80 -> printf_loop OUT OUTFP fuel s args cnt o = Ret (Ok (r, o ++ concat ps)).
Proof.
  induction fuel as [|fuel IH]; intros s args cnt ps r o P H; [discriminate|].
  cbn [printf_pieces_loop_f] in P. cbn [printf_loop].
  destruct s as [|c s1]; [discriminate|].
  destruct (c =? 0). { injection P as <- <-. cbn [concat]. rewrite app_nil_r. reflexivity. }
  cbv zeta in P |- *. remember (lit_run (c :: s1)) as lit eqn:Hlit. clear Hlit.
  destruct (skipn (Datatypes.length lit) (c :: s1)) as [|c1 s2]; [discriminate|].
  destruct ((c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end); [discriminate|].
  destruct (0 <? zlength lit).
  - destruct (INT_MAX - cnt <? zlength lit); [discriminate|].
    destruct (printf_pieces_loop_f FPP_gz fuel (c1 :: s2) args (cnt + zlength lit)) as [[ps' r']|] eqn:R; [|discriminate].
    injection P as <- <-. cbn [concat] in H |- *.
    rewrite (mbind_run (OUT lit) _ o tt (o ++ lit) (out_run lit o ltac:(zlsolve))). cbv beta.
    rewrite (IH _ _ _ _ _ (o ++ lit) R ltac:(zlsolve)). rewrite <- app_assoc. reflexivity.
  - destruct (parse_dir s2) as [[d s3]|]; [|discriminate]. destruct args as [|a args']; [discriminate|].
    destruct (conv_pieces_f FPP_gz cnt d a) as [[ps1 cnt']|] eqn:C; [|discriminate].
    destruct (printf_pieces_loop_f FPP_gz fuel s3 args' cnt') as [[ps2 r2]|] eqn:R; [|discriminate].
    injection P as <- <-. cbn [concat app] in H |- *. rewrite concat_app in H |- *.
    rewrite (mbind_run (OUT []) _ o tt (o ++ []) (out_run [] o ltac:(zlsolve))). cbv beta. rewrite app_nil_r.
    rewrite (mbind_run (conv OUT OUTFP cnt d a) _ o cnt' (o ++ concat ps1) (conv_run cnt d a ps1 cnt' o C ltac:(zlsolve))).
    cbv beta. rewrite (IH _ _ _ _ _ (o ++ concat ps1) R ltac:(zlsolve)). rewrite <- app_assoc. reflexivity.
Qed.
End Run.

(* ------------------------------------------------------------------------- *)
(* The count at the five shapes                                             *)
(* ------------------------------------------------------------------------- *)

Lemma lit_run_text : forall l, Forall (fun c => c <> 0 /\ c <> 37) l -> lit_run (l ++ [0]) = l.
Proof.
  induction l as [|a l IH]; intros H; [reflexivity|].
  inversion H as [|a' l' [Ha0 Ha37] Hl]; subst. cbn [app lit_run].
  rewrite (proj2 (Z.eqb_neq a 0) Ha0), (proj2 (Z.eqb_neq a 37) Ha37). cbn [orb]. rewrite (IH Hl). reflexivity.
Qed.

Lemma skipn_len_app : forall (l m : list Z), skipn (length l) (l ++ m) = m.
Proof. induction l as [|a l IH]; intros m; [reflexivity|]. cbn [length app skipn]. apply IH. Qed.

(** The pieces of a text: itself, in one piece (none for the empty text), when it is at most INT_MAX long. *)
Lemma pp_text : forall F l, Forall (fun c => c <> 0 /\ c <> 37) l ->
  printf_pieces_f F (l ++ [0]) [] =
  match l with [] => Some ([], 0) | _ => if INT_MAX - 0 <? zlength l then None else Some ([l], zlength l) end.
Proof.
  intros F l H. destruct l as [|c0 rest]; [reflexivity|].
  inversion H as [|a' l' [Hc0 Hc37] Hl]; subst.
  unfold printf_pieces_f. rewrite length_app. cbn [length]. rewrite Nat.add_1_r.
  cbn [printf_pieces_loop_f app]. rewrite (proj2 (Z.eqb_neq c0 0) Hc0).
  change (c0 :: rest ++ [0]) with ((c0 :: rest) ++ [0]). rewrite (lit_run_text (c0 :: rest) H).
  rewrite skipn_len_app.
  change ((0 =? 37) && true) with false.
  replace (0 <? zlength (c0 :: rest)) with true by (symmetry; apply Z.ltb_lt; unfold zlength; cbn [length]; lia).
  destruct (INT_MAX - 0 <? zlength (c0 :: rest)); [reflexivity|].
  cbn [printf_pieces_loop_f]. rewrite Z.add_0_l. reflexivity.
Qed.

(* the harness's one-directive formats (the plain printf lemmas, at this copy) *)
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
  match F (SoftFloat.f128_of_d dd) 0 (-1) 0 102 with
  | Some (out, r) => if (r <? 0) || (INT_MAX <? r) then None else Some ([out], r)
  | None => None end.
Proof. intros. reflexivity. Qed.

Lemma pieces_count5 : forall fmt args ps r, IcptSnB.vsn_shapeA fmt args -> Forall (fun c => 0 < c < 256) fmt ->
  printf_pieces_f FPP_gz (fmt ++ [0]) (map gz_parg args) = Some (ps, r) -> r = zlength (concat ps).
Proof.
  intros fmt args ps r HSH HF PP.
  destruct HSH as [([-> | ->] & v & ->) | [(-> & md & a & ->) | [(-> & s & ->) | (NP & ->)]]].
  - (* "%d" *)
    cbn [app map gz_parg] in PP. rewrite pp_D, conv_D in PP.
    destruct (INTMAX_MAX <? v mod 2 ^ 64);
      destruct (int_pieces _ _ _ _ _ _ _ _) as [[ps1 c]|] eqn:E; try discriminate;
      injection PP as <- <-; apply PCountA.int_pieces_len_c in E; try (left; reflexivity);
      cbn [concat app]; rewrite app_nil_r; lia.
  - (* "%c" *)
    cbn [app map gz_parg] in PP. rewrite pp_C, conv_C in PP.
    destruct (tail_pieces _ _ _ _ _ _) as [[ps1 c]|] eqn:E; [| discriminate].
    injection PP as <- <-. apply PCountA.tail_pieces_len_c in E; [| left; reflexivity].
    cbn [concat app]. rewrite app_nil_r. lia.
  - (* "%f" *)
    cbn [app map gz_parg] in PP. rewrite pp_F, conv_F in PP. unfold FPP_gz in PP.
    destruct (FmtFp.fmt_fp [] _ _ _ _ _) as [[o c]|] eqn:E; [| discriminate].
    destruct ((c <? 0) || (INT_MAX <? c)); [discriminate|].
    injection PP as <- <-.
    assert (PD : PSF.promoted_double (fst (fp_convert fmt_single fmt_double md a))) by (exists md, a; reflexivity).
    rewrite (FpCountFA.fpf_len _ _ _ PD E). cbn [concat app]. rewrite !app_nil_r. reflexivity.
  - (* "%s" *)
    cbn [app map gz_parg] in PP. rewrite pp_S, conv_S in PP.
    destruct (INT_MAX <=? zlength s); [discriminate|].
    destruct (tail_pieces _ _ _ _ _ _) as [[ps1 c]|] eqn:E; [| discriminate].
    injection PP as <- <-. apply PCountA.tail_pieces_len_c in E; [| left; reflexivity].
    cbn [concat app]. rewrite app_nil_r. lia.
  - (* a text with no '%' *)
    assert (TX : Forall (fun c => c <> 0 /\ c <> 37) fmt).
    { apply Forall_forall. intros x Hx. rewrite Forall_forall in HF, NP.
      pose proof (HF x Hx). pose proof (NP x Hx). split; lia. }
    cbn [map] in PP. rewrite (pp_text FPP_gz fmt TX) in PP.
    destruct fmt as [|c0 rest]; [injection PP as <- <-; reflexivity|].
    destruct (INT_MAX - 0 <? zlength (c0 :: rest)); [discriminate|].
    injection PP as <- <-. cbn [concat]. rewrite app_nil_r. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* HGVS_A                                                                    *)
(* ------------------------------------------------------------------------- *)

(** At the five shapes, a text of at most 80 bytes from the copy of the plain instance's vsnprintf is GzFPA's printf
    model of the call into vsnprintf's string sink, with the text's length as the count. *)
Theorem hgvs_a : forall fmt args out, IcptSnB.vsn_shapeA fmt args -> Forall (fun c => 0 < c < 256) fmt ->
  zlength out <= 80 -> gvs_of FPP_gz fmt args = Some out -> IVsnHK.vsn_modelA fmt (map gz_parg args) out.
Proof.
  intros fmt args out HSH HF HL HG. unfold gvs_of in HG.
  destruct (printf_pieces_f FPP_gz (fmt ++ [0]) (map gz_parg args)) as [[ps r]|] eqn:PP; [| discriminate].
  injection HG as <-.
  pose proof (pieces_count5 fmt args ps r HSH HF PP) as Er.
  unfold IVsnHK.vsn_modelA. unfold printf_model.
  lazymatch goal with |- printf_loop ?O ?OF _ _ _ _ _ = _ =>
    rewrite (printf_loop_run O OF ltac:(intros; reflexivity) ltac:(intros; reflexivity) _ _ _ _ ps r [] PP
               ltac:(unfold zlength in *; cbn [length]; lia)) end.
  rewrite Er. reflexivity.
Qed.
