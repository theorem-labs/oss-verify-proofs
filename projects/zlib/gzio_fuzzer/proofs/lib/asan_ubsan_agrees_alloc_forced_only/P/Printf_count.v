(* SPDX-License-Identifier: MIT *)
(* gzio c3: printf's count is the length of its text.  The count [printf_pieces_f] returns (what vsnprintf
   returns) is the total length of its pieces, if the fmt_fp pieces function [FPP] counts its own output.  The
   gz model's gzvprintf takes vsnprintf's result as the output's length, so its contract needs this. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import PrintfModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma zlength_concat_app_c : forall {A} (ps qs : list (list A)),
  zlength (concat (ps ++ qs)) = zlength (concat ps) + zlength (concat qs).
Proof. intros. unfold zlength. rewrite concat_app, length_app. lia. Qed.
Lemma zlength_concat_cons_c : forall {A} (p : list A) ps, zlength (concat (p :: ps)) = zlength p + zlength (concat ps).
Proof. intros. unfold zlength. cbn [concat]. rewrite length_app. lia. Qed.
Lemma zlength_concat_nil_c : forall {A}, zlength (concat (@nil (list A))) = 0.
Proof. reflexivity. Qed.
Lemma zlength_concat6_c : forall (p1 p2 p3 p4 : list (list Z)) (a b : list Z),
  zlength (concat (p1 ++ [a] ++ p2 ++ p3 ++ [b] ++ p4)) =
  zlength (concat p1) + zlength a + zlength (concat p2) + zlength (concat p3) + zlength b + zlength (concat p4).
Proof. intros. unfold zlength. rewrite !concat_app. cbn [concat]. rewrite !app_nil_r, !length_app. lia. Qed.

(* one flag bit of a word: clear or set *)
Lemma land_bit_c : forall a n, 0 <= n -> Z.land a (2 ^ n) = 0 \/ Z.land a (2 ^ n) = 2 ^ n.
Proof.
  intros a n Hn. destruct (Z.testbit a n) eqn:E; [right | left]; apply Z.bits_inj'; intros i Hi;
    rewrite Z.land_spec, Z.pow2_bits_eqb by lia; destruct (Z.eqb_spec n i) as [<-|NE];
    rewrite ?E, ?Z.bits_0, ?andb_true_r, ?andb_false_r; try reflexivity.
Qed.
Lemma land_lxor_c : forall a b c, Z.land (Z.lxor a b) c = Z.lxor (Z.land a c) (Z.land b c).
Proof.
  intros. apply Z.bits_inj'. intros i _. rewrite Z.land_spec, !Z.lxor_spec, !Z.land_spec.
  destruct (Z.testbit a i), (Z.testbit b i), (Z.testbit c i); reflexivity.
Qed.

(* the three padding conditions of tail_pieces depend only on the LEFT_ADJ and ZERO_PAD bits *)
Lemma pad_flags_c : forall fl, Z.land fl LEFT_ADJ = 0 \/ Z.land fl ZERO_PAD = 0 ->
  let t1 := Z.land fl (Z.lor LEFT_ADJ ZERO_PAD) =? 0 in
  let t2 := Z.land (Z.lxor fl ZERO_PAD) (Z.lor LEFT_ADJ ZERO_PAD) =? 0 in
  let t4 := Z.land (Z.lxor fl LEFT_ADJ) (Z.lor LEFT_ADJ ZERO_PAD) =? 0 in
  (Z.b2z t1 + Z.b2z t2 + Z.b2z t4 = 1).
Proof.
  intros fl H. cbv zeta. rewrite !land_lxor_c. unfold LEFT_ADJ, ZERO_PAD in *.
  replace (Z.lor 8192 65536) with 73728 by reflexivity.
  replace (Z.land fl 73728) with (Z.lor (Z.land fl 8192) (Z.land fl 65536))
    by (change 73728 with (Z.lor 8192 65536); rewrite Z.land_lor_distr_r; reflexivity).
  destruct (land_bit_c fl 13 ltac:(lia)) as [A|A]; destruct (land_bit_c fl 16 ltac:(lia)) as [B|B];
    change (2 ^ 13) with 8192 in A; change (2 ^ 16) with 65536 in B; rewrite A, B in *;
    first [ reflexivity | destruct H as [H|H]; discriminate H ].
Qed.

Lemma pad_pieces_len_c : forall c w l f q, pad_pieces c w l f = Some q ->
  zlength (concat q) = if (Z.land f (Z.lor LEFT_ADJ ZERO_PAD) =? 0) && (l <? w) then w - l else 0.
Proof.
  intros c w l f q E. unfold pad_pieces in E.
  destruct (Z.land f (Z.lor LEFT_ADJ ZERO_PAD) =? 0); destruct (w <=? l) eqn:W; cbn [negb orb andb] in E |- *.
  - inversion E; subst. replace (l <? w) with false by (symmetry; apply Z.ltb_ge; apply Z.leb_le in W; lia). reflexivity.
  - destruct (256 <=? w - l); [discriminate|]. inversion E; subst.
    replace (l <? w) with true by (symmetry; apply Z.ltb_lt; apply Z.leb_gt in W; lia).
    rewrite zlength_concat_cons_c, zlength_concat_nil_c. unfold zlength, zrepeat. rewrite repeat_length.
    apply Z.leb_gt in W. lia.
  - inversion E; subst. reflexivity.
  - inversion E; subst. reflexivity.
Qed.

Lemma tail_pieces_len_c : forall cnt fl w p prefix body ps r,
  tail_pieces cnt fl w p prefix body = Some (ps, r) ->
  Z.land fl LEFT_ADJ = 0 \/ Z.land fl ZERO_PAD = 0 ->
  r = cnt + zlength (concat ps).
Proof.
  intros cnt fl w p prefix body ps r E HF. unfold tail_pieces in E. cbv zeta in E.
  set (pl := zlength prefix) in *. set (n := zlength body) in *.
  destruct (INT_MAX - pl <? Z.max p n); [discriminate|].
  destruct (INT_MAX - cnt <? Z.max w (pl + Z.max p n)); [discriminate|].
  destruct (pad_pieces 32 (Z.max w (pl + Z.max p n)) (pl + Z.max p n) fl) as [p1|] eqn:P1; [|discriminate].
  destruct (pad_pieces 48 (Z.max w (pl + Z.max p n)) (pl + Z.max p n) (Z.lxor fl ZERO_PAD)) as [p2|] eqn:P2; [|discriminate].
  destruct (pad_pieces 48 (Z.max p n) n 0) as [p3|] eqn:P3; [|discriminate].
  destruct (pad_pieces 32 (Z.max w (pl + Z.max p n)) (pl + Z.max p n) (Z.lxor fl LEFT_ADJ)) as [p4|] eqn:P4; [|discriminate].
  inversion E; subst ps r. clear E.
  apply pad_pieces_len_c in P1, P2, P3, P4.
  lazymatch goal with |- _ = _ + zlength (concat ?L) => change L with (p1 ++ [prefix] ++ p2 ++ p3 ++ [body] ++ p4) end.
  rewrite zlength_concat6_c.
  rewrite P1, P2, P3, P4. rewrite Z.land_0_l. cbn [Z.eqb andb].
  pose proof (pad_flags_c fl HF) as PF. cbv zeta in PF.
  assert (PL0 : 0 <= pl) by (unfold pl, zlength; lia). assert (N0 : 0 <= n) by (unfold n, zlength; lia).
  destruct (pl + Z.max p n <? Z.max w (pl + Z.max p n)) eqn:LT; rewrite ?andb_true_r, ?andb_false_r.
  - apply Z.ltb_lt in LT.
    destruct (n <? Z.max p n) eqn:LN; [apply Z.ltb_lt in LN | apply Z.ltb_ge in LN];
    destruct (Z.land fl (Z.lor LEFT_ADJ ZERO_PAD) =? 0), (Z.land (Z.lxor fl ZERO_PAD) (Z.lor LEFT_ADJ ZERO_PAD) =? 0),
             (Z.land (Z.lxor fl LEFT_ADJ) (Z.lor LEFT_ADJ ZERO_PAD) =? 0); cbn [Z.b2z] in PF |- *; lia.
  - apply Z.ltb_ge in LT.
    destruct (n <? Z.max p n) eqn:LN; [apply Z.ltb_lt in LN | apply Z.ltb_ge in LN];
    destruct (Z.land fl (Z.lor LEFT_ADJ ZERO_PAD) =? 0), (Z.land (Z.lxor fl ZERO_PAD) (Z.lor LEFT_ADJ ZERO_PAD) =? 0),
             (Z.land (Z.lxor fl LEFT_ADJ) (Z.lor LEFT_ADJ ZERO_PAD) =? 0); cbn [Z.b2z] in PF |- *; lia.
Qed.

Lemma lnot_zp_c : forall fl, Z.land (Z.land fl (Z.lnot ZERO_PAD)) ZERO_PAD = 0.
Proof. intros fl. rewrite <- Z.land_assoc. change (Z.land (Z.lnot ZERO_PAD) ZERO_PAD) with 0. apply Z.land_0_r. Qed.

Lemma int_pieces_len_c : forall cnt fl w p xp argi prefix body ps r,
  int_pieces cnt fl w p xp argi prefix body = Some (ps, r) ->
  Z.land fl LEFT_ADJ = 0 \/ Z.land fl ZERO_PAD = 0 ->
  r = cnt + zlength (concat ps).
Proof.
  intros cnt fl w p xp argi prefix body ps r E HF. unfold int_pieces in E. cbv zeta in E.
  destruct (xp && (p <? 0)); [discriminate|].
  assert (HF' : Z.land (if xp then Z.land fl (Z.lnot ZERO_PAD) else fl) LEFT_ADJ = 0
                \/ Z.land (if xp then Z.land fl (Z.lnot ZERO_PAD) else fl) ZERO_PAD = 0)
    by (destruct xp; [right; apply lnot_zp_c | exact HF]).
  destruct ((argi =? 0) && (p =? 0)); eapply tail_pieces_len_c; eassumption.
Qed.

Section Count.
  Variable FPP : Z -> Z -> Z -> Z -> Z -> option (list Z * Z).
  (** the fmt_fp pieces function counts its own output *)
  Hypothesis FPP_len : forall y w p fl t out r, FPP y w p fl t = Some (out, r) -> r = zlength out.

  Lemma conv_pieces_len_c : forall cnt d a ps r, conv_pieces_f FPP cnt d a = Some (ps, r) -> r = cnt + zlength (concat ps).
  Proof.
    intros cnt d a ps r E. unfold conv_pieces_f in E. cbv zeta in E.
    set (fl := if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD)) in *.
    assert (HF : Z.land fl LEFT_ADJ = 0 \/ Z.land fl ZERO_PAD = 0).
    { unfold fl. destruct (Z.land (d_fl d) LEFT_ADJ =? 0) eqn:L; [left; apply Z.eqb_eq; exact L | right; apply lnot_zp_c]. }
    assert (HZ : forall x, Z.land (Z.land x (Z.lnot ZERO_PAD)) LEFT_ADJ = 0 \/ Z.land (Z.land x (Z.lnot ZERO_PAD)) ZERO_PAD = 0)
      by (intros x; right; apply lnot_zp_c).
    destruct a as [s| |i|u|u|dd].
    - destruct (negb (d_ty d =? T_PTR)); [discriminate|].
      destruct ((d_p d <? 0) && (INT_MAX <=? zlength s)); [discriminate|].
      eapply tail_pieces_len_c; [exact E | apply HZ].
    - destruct (negb (d_ty d =? T_PTR)); [discriminate|].
      destruct ((d_p d <? 0) && (INT_MAX <=? zlength NULLSTR)); [discriminate|].
      eapply tail_pieces_len_c; [exact E | apply HZ].
    - destruct (negb (d_ty d =? T_INT)); [discriminate|].
      destruct (d_t d =? 99); [eapply tail_pieces_len_c; [exact E | apply HZ]|].
      destruct (INTMAX_MAX <? i mod 2 ^ 64);
        [| destruct (negb (Z.land fl MARK_POS =? 0)); [| destruct (negb (Z.land fl PAD_POS =? 0))]];
        cbv beta iota in E; eapply int_pieces_len_c; eassumption.
    - destruct (negb (d_ty d =? T_UINT)); [discriminate|].
      destruct (d_t d =? 117); eapply int_pieces_len_c; eassumption.
    - destruct (negb (d_ty d =? T_SIZET)); [discriminate|].
      destruct (d_t d =? 117); [eapply int_pieces_len_c; eassumption | discriminate].
    - destruct (negb (d_ty d =? T_DBL)); [discriminate|].
      destruct (d_xp d && (d_p d <? 0)); [discriminate|].
      destruct ((1 <? d_w d) || (2 ^ 20 <=? d_p d)); [discriminate|].
      lazymatch type of E with context [FPP ?y ?w ?p ?f ?t] => destruct (FPP y w p f t) as [[out r0]|] eqn:EF end;
        [|discriminate].
      destruct ((r0 <? 0) || (INT_MAX - cnt <? r0)); [discriminate|].
      inversion E; subst ps r. apply FPP_len in EF. subst r0.
      rewrite zlength_concat_cons_c, zlength_concat_nil_c. lia.
  Qed.

  Lemma printf_pieces_loop_len_c : forall fuel s args cnt ps r,
    printf_pieces_loop_f FPP fuel s args cnt = Some (ps, r) -> r = cnt + zlength (concat ps).
  Proof.
    induction fuel as [|fuel IH]; intros s args cnt ps r E; [discriminate|].
    destruct s as [|c s']; cbn [printf_pieces_loop_f] in E; [discriminate|].
    destruct (c =? 0); cbn beta iota in E; [inversion E; subst; rewrite zlength_concat_nil_c; lia|].
    (* the literal run as a variable: inversion would unfold it on one side only *)
    remember (lit_run (c :: s')) as lit eqn:Elit.
    lazymatch type of E with context [skipn ?k (c :: s')] => destruct (skipn k (c :: s')) as [|c1 s2] eqn:S1 end;
      cbn beta iota in E; [discriminate|].
    lazymatch type of E with context [if ?b then None else _] => destruct b end; cbn beta iota in E; [discriminate|].
    destruct (0 <? zlength lit); cbn beta iota in E.
    - destruct (INT_MAX - cnt <? zlength lit); cbn beta iota in E; [discriminate|].
      destruct (printf_pieces_loop_f FPP fuel (c1 :: s2) args (cnt + zlength lit)) as [[ps' r']|] eqn:R;
        cbn beta iota in E; [|discriminate].
      inversion E; subst ps r. apply IH in R. rewrite zlength_concat_cons_c. lia.
    - destruct (parse_dir s2) as [[d s3]|]; cbn beta iota in E; [|discriminate].
      destruct args as [|a args']; cbn beta iota in E; [discriminate|].
      destruct (conv_pieces_f FPP cnt d a) as [[ps1 cnt']|] eqn:C; cbn beta iota in E; [|discriminate].
      destruct (printf_pieces_loop_f FPP fuel s3 args' cnt') as [[ps' r']|] eqn:R; cbn beta iota in E; [|discriminate].
      inversion E; subst ps r. apply IH in R. apply conv_pieces_len_c in C.
      rewrite zlength_concat_cons_c, zlength_concat_app_c. change (zlength (@nil Z)) with 0. lia.
  Qed.

  Theorem printf_pieces_count : forall fmt args ps r,
    printf_pieces_f FPP fmt args = Some (ps, r) -> r = zlength (concat ps).
  Proof. intros fmt args ps r E. apply printf_pieces_loop_len_c in E. lia. Qed.
End Count.
