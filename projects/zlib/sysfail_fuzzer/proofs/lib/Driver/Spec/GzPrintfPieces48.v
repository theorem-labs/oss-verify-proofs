(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_model2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
Import ListNotations.
Open Scope Z_scope.

 

Local Lemma digits_aux_len : forall fuel base dig x acc,
  zlength acc <= zlength (digits_aux fuel base dig x acc) <= Z.of_nat fuel + zlength acc.
Proof.
  induction fuel as [|f IH]; intros base dig x acc; cbn [digits_aux].
  - lia.
  - destruct (x =? 0).
    + lia.
    + specialize (IH base dig (x / base) (dig (x mod base) :: acc)).
      unfold zlength in *. cbn [length] in IH. lia.
Qed.

Local Lemma zlength_nil : zlength (@nil Z) = 0.
Proof. reflexivity. Qed.

Local Lemma dec_len : forall x, 0 <= zlength (dec_digits x) <= 20.
Proof.
  intros x. unfold dec_digits. pose proof (digits_aux_len 20 10 (fun v => 48 + v) x []) as H.
  rewrite zlength_nil in H. lia.
Qed.

Local Lemma hex_len : forall l x, 0 <= zlength (hex_digits l x) <= 16.
Proof.
  intros l x. unfold hex_digits. pose proof (digits_aux_len 16 16 (fun v => Z.lor (znth XDIGITS v) l) x []) as H.
  rewrite zlength_nil in H. lia.
Qed.

Local Lemma oct_len : forall x, 0 <= zlength (oct_digits x) <= 22.
Proof.
  intros x. unfold oct_digits. pose proof (digits_aux_len 22 8 (fun v => 48 + v) x []) as H.
  rewrite zlength_nil in H. lia.
Qed.

Local Lemma pad_some : forall c w l fl, w - l < 256 -> exists q, pad_pieces c w l fl = Some q.
Proof.
  intros c w l fl H. unfold pad_pieces.
  destruct (negb (Z.land fl (Z.lor LEFT_ADJ ZERO_PAD) =? 0) || (w <=? l))%bool; [eauto|].
  rewrite (proj2 (Z.leb_gt 256 (w - l)) H). eauto.
Qed.

Local Lemma tail_pieces_some : forall cnt fl w p prefix body,
  0 <= Z.max p (zlength body) <= INT_MAX - zlength prefix ->
  Z.max w (zlength prefix + Z.max p (zlength body)) <= INT_MAX - cnt ->
  Z.max w (zlength prefix + Z.max p (zlength body)) - (zlength prefix + Z.max p (zlength body)) < 256 ->
  Z.max p (zlength body) - zlength body < 256 ->
  exists ps, tail_pieces cnt fl w p prefix body
             = Some (ps, cnt + Z.max w (zlength prefix + Z.max p (zlength body))).
Proof.
  intros cnt fl w p prefix body H1 H2 H3 H4. unfold tail_pieces. cbv zeta.
  rewrite (proj2 (Z.ltb_ge (INT_MAX - zlength prefix) (Z.max p (zlength body)))) by lia.
  rewrite (proj2 (Z.ltb_ge (INT_MAX - cnt) (Z.max w (zlength prefix + Z.max p (zlength body))))) by lia.
  destruct (pad_some 32 (Z.max w (zlength prefix + Z.max p (zlength body))) (zlength prefix + Z.max p (zlength body)) fl H3)
    as [q1 E1]. rewrite E1.
  destruct (pad_some 48 (Z.max w (zlength prefix + Z.max p (zlength body))) (zlength prefix + Z.max p (zlength body))
              (Z.lxor fl ZERO_PAD) H3) as [q2 E2]. rewrite E2.
  destruct (pad_some 48 (Z.max p (zlength body)) (zlength body) 0 H4) as [q3 E3]. rewrite E3.
  destruct (pad_some 32 (Z.max w (zlength prefix + Z.max p (zlength body))) (zlength prefix + Z.max p (zlength body))
              (Z.lxor fl LEFT_ADJ) H3) as [q4 E4]. rewrite E4.
  eexists. reflexivity.
Qed.

 
Local Lemma int_tail_some : forall cnt fl w argi prefix body,
  0 <= cnt <= 40000 -> 0 <= w <= 8 -> zlength prefix <= 2 -> 0 <= zlength body <= 22 ->
  exists ps c, int_pieces cnt fl w (-1) false argi prefix body = Some (ps, c) /\ cnt <= c <= cnt + 25.
Proof.
  intros cnt fl w argi prefix body Hc Hw Hp Hb. unfold int_pieces. cbn [andb negb].
  replace (-1 =? 0) with false by reflexivity. rewrite andb_false_r.
  assert (Hpl : 0 <= zlength prefix) by (unfold zlength; lia).
  destruct (argi =? 0).
  - destruct (tail_pieces_some cnt fl w (Z.max (-1) (zlength body + 1)) prefix body) as [ps E];
      [unfold INT_MAX; lia | unfold INT_MAX; lia | lia | lia |].
    exists ps. eexists. split; [exact E | lia].
  - destruct (tail_pieces_some cnt fl w (Z.max (-1) (zlength body + 0)) prefix body) as [ps E];
      [unfold INT_MAX; lia | unfold INT_MAX; lia | lia | lia |].
    exists ps. eexists. split; [exact E | lia].
Qed.

 
Local Ltac fin :=
  first [ lia
        | (unfold zlength; cbn [length]; lia)
        | match goal with
          | |- context [zlength (dec_digits ?x)] => pose proof (dec_len x); lia
          | |- context [zlength (hex_digits ?l ?x)] => pose proof (hex_len l x); lia
          | |- context [zlength (oct_digits ?x)] => pose proof (oct_len x); lia
          end ].

 

 
Local Lemma conv_i_some : forall cnt fl w i, (fl = 0 \/ fl = 8192) -> 0 <= w <= 8 -> 0 <= cnt <= 40000 ->
  exists ps c, conv_pieces cnt (mkDir fl w (-1) false 100 10) (PA_i i) = Some (ps, c) /\ cnt <= c <= cnt + 25.
Proof.
  intros cnt fl w i Hfl Hw Hc. unfold conv_pieces. cbn [d_fl d_w d_p d_xp d_t d_ty].
  destruct Hfl as [-> | ->]; cbn -[int_pieces dec_digits];
    destruct (INTMAX_MAX <? i mod 2 ^ 64);
    apply int_tail_some; fin.
Qed.

 
Local Lemma conv_li_some : forall cnt i, 0 <= cnt <= 40000 ->
  exists ps c, conv_pieces cnt (mkDir 0 0 (-1) false 100 13) (PA_li i) = Some (ps, c) /\ cnt <= c <= cnt + 25.
Proof.
  intros cnt i Hc. unfold conv_pieces. cbn -[int_pieces dec_digits].
  destruct (INTMAX_MAX <? i mod 2 ^ 64);
    apply int_tail_some; fin.
Qed.

 
Local Lemma conv_u_some : forall cnt fl w t u, (fl = 0 \/ fl = 65536) -> (t = 117 \/ t = 120) -> 0 <= w <= 8 ->
  0 <= cnt <= 40000 ->
  exists ps c, conv_pieces cnt (mkDir fl w (-1) false t 11) (PA_u u) = Some (ps, c) /\ cnt <= c <= cnt + 25.
Proof.
  intros cnt fl w t u Hfl Ht Hw Hc. unfold conv_pieces. cbn [d_fl d_w d_p d_xp d_t d_ty].
  destruct Hfl as [-> | ->]; destruct Ht as [-> | ->]; cbn -[int_pieces dec_digits hex_digits];
    try (rewrite andb_false_r; cbn -[int_pieces dec_digits hex_digits]);
    apply int_tail_some; fin.
Qed.

 
Local Lemma conv2_c_some : forall cnt i, 0 <= cnt <= 40000 ->
  exists ps, conv_pieces2 cnt (mkDir 0 0 (-1) false 99 10) (PA_i i) = Some (ps, cnt + 1).
Proof.
  intros cnt i Hc. unfold conv_pieces2. cbn -[tail_pieces].
  match goal with |- context [tail_pieces ?c ?f ?w ?p ?pr ?b] =>
    destruct (tail_pieces_some c f w p pr b) as [ps E]; try (unfold zlength, INT_MAX; cbn [length]; lia) end.
  exists ps. rewrite E. f_equal; try f_equal; unfold zlength; cbn [length]; lia.
Qed.

 
Local Lemma conv2_o_some : forall cnt u, 0 <= cnt <= 40000 ->
  exists ps c, conv_pieces2 cnt (mkDir 0 0 (-1) false 111 11) (PA_u u) = Some (ps, c) /\ cnt <= c <= cnt + 25.
Proof.
  intros cnt u Hc. unfold conv_pieces2. cbn -[int_pieces oct_digits].
  apply int_tail_some; fin.
Qed.

Local Lemma zlength_firstn : forall (l : list Z) n, 0 <= n <= zlength l -> zlength (firstn (Z.to_nat n) l) = n.
Proof.
  intros l n Hn. unfold zlength in *. rewrite length_firstn. lia.
Qed.

 
Local Lemma conv_s_some : forall cnt s, zlength s <= 255 -> 0 <= cnt <= 40000 ->
  exists ps, conv_pieces cnt (mkDir 0 0 (-1) false 115 9) (PA_s s) = Some (ps, cnt + zlength s).
Proof.
  intros cnt s Hs Hc. assert (Hs0 : 0 <= zlength s) by (unfold zlength; lia).
  unfold conv_pieces. cbn -[tail_pieces zlength].
  rewrite (proj2 (Z.leb_gt INT_MAX (zlength s))) by (unfold INT_MAX; lia). cbn -[tail_pieces zlength].
  match goal with |- context [tail_pieces ?c ?f ?w ?p ?pr ?b] =>
    destruct (tail_pieces_some c f w p pr b) as [ps E];
    rewrite ?zlength_firstn, ?zlength_nil by lia; try (unfold INT_MAX; lia) end.
  exists ps. rewrite E. rewrite ?zlength_firstn, ?zlength_nil by lia. f_equal; try f_equal; lia.
Qed.

 
Local Lemma conv2_star_some : forall cnt wc s, 0 <= wc <= zlength s -> zlength s <= 40000 -> 0 <= cnt <= 40000 ->
  exists ps, conv_pieces2 cnt (star_dir (mkDir 0 0 0 true 115 9) wc) (PA_s s) = Some (ps, cnt + wc).
Proof.
  intros cnt wc s Hw Hs Hc. unfold conv_pieces2, star_dir. cbn [d_fl d_w d_p d_xp d_t d_ty].
  cbn -[conv_pieces zlength]. unfold conv_pieces. cbn [d_fl d_w d_p d_xp d_t d_ty].
  rewrite (proj2 (Z.ltb_ge wc 0)) by lia. cbn -[tail_pieces zlength].
  replace (Z.min (zlength s) wc) with wc by lia.
  match goal with |- context [tail_pieces ?c ?f ?w ?p ?pr ?b] =>
    destruct (tail_pieces_some c f w p pr b) as [ps E];
    rewrite ?zlength_firstn, ?zlength_nil by lia; try (unfold INT_MAX; lia) end.
  exists ps. rewrite E. rewrite ?zlength_firstn, ?zlength_nil by lia. f_equal; try f_equal; lia.
Qed.




Local Lemma eq0 : forall x, printf_pieces2 [37; 100; 0] [PA_i x] =
  match conv_pieces 0 (mkDir 0 0 (-1) false 100 10) (PA_i x) with
  | Some (ps1, c1) => Some ([] :: ps1 ++ [], c1) | None => None end.
Proof. intros. reflexivity. Qed.

Local Lemma eq1 : forall u, printf_pieces2 [37; 117; 0] [PA_u u] =
  match conv_pieces 0 (mkDir 0 0 (-1) false 117 11) (PA_u u) with
  | Some (ps1, c1) => Some ([] :: ps1 ++ [], c1) | None => None end.
Proof. intros. reflexivity. Qed.

Local Lemma eq2 : forall u, printf_pieces2 [37; 120; 0] [PA_u u] =
  match conv_pieces 0 (mkDir 0 0 (-1) false 120 11) (PA_u u) with
  | Some (ps1, c1) => Some ([] :: ps1 ++ [], c1) | None => None end.
Proof. intros. reflexivity. Qed.

Local Lemma eq3 : forall s, printf_pieces2 [37; 115; 0] [PA_s s] =
  match conv_pieces 0 (mkDir 0 0 (-1) false 115 9) (PA_s s) with
  | Some (ps1, c1) => Some ([] :: ps1 ++ [], c1) | None => None end.
Proof. intros. reflexivity. Qed.

Local Lemma eq4 : forall i, printf_pieces2 [37; 99; 0] [PA_i i] =
  match conv_pieces2 0 (mkDir 0 0 (-1) false 99 10) (PA_i i) with
  | Some (ps1, c1) => Some ([] :: ps1 ++ [], c1) | None => None end.
Proof. intros. reflexivity. Qed.

Local Lemma eq5 : forall x1 x2 x3,
  printf_pieces2 [37; 108; 100; 124; 37; 53; 100; 124; 37; 45; 53; 100; 0] [PA_li x1; PA_i x2; PA_i x3] =
  let? (ps1, c1) := conv_pieces 0 (mkDir 0 0 (-1) false 100 13) (PA_li x1) in
  let? (ps, r) :=
    (if INT_MAX - c1 <? 1 then None else
     let? (ps, r) :=
       (let? (ps2, c2) := conv_pieces (c1 + 1) (mkDir 0 5 (-1) false 100 10) (PA_i x2) in
        let? (ps, r) :=
          (if INT_MAX - c2 <? 1 then None else
           let? (ps, r) :=
             (let? (ps3, c3) := conv_pieces (c2 + 1) (mkDir 8192 5 (-1) false 100 10) (PA_i x3) in
              Some ([] :: ps3 ++ [], c3)) in
           Some ([124] :: ps, r)) in
        Some ([] :: ps2 ++ ps, r)) in
     Some ([124] :: ps, r)) in
  Some ([] :: ps1 ++ ps, r).
Proof. intros. reflexivity. Qed.

Local Lemma eq6 : forall pv s, printf_pieces2 [37; 46; 42; 115; 0] [PA_i pv; PA_s s] =
  match conv_pieces2 0 (star_dir (mkDir 0 0 0 true 115 9) pv) (PA_s s) with
  | Some (ps1, c1) => Some ([] :: ps1 ++ [], c1) | None => None end.
Proof. intros. reflexivity. Qed.

Local Lemma eq7 : forall s, printf_pieces2 [37; 115; 37; 115; 0] [PA_s s; PA_s s] =
  let? (ps1, c1) := conv_pieces 0 (mkDir 0 0 (-1) false 115 9) (PA_s s) in
  let? (ps, r) :=
    (let? (ps2, c2) := conv_pieces c1 (mkDir 0 0 (-1) false 115 9) (PA_s s) in Some ([] :: ps2 ++ [], c2)) in
  Some ([] :: ps1 ++ ps, r).
Proof. intros. reflexivity. Qed.

Local Lemma eq8 : forall u, printf_pieces2 [37; 48; 56; 120; 58; 37; 111; 0] [PA_u u; PA_u u] =
  let? (ps1, c1) := conv_pieces 0 (mkDir 65536 8 (-1) false 120 11) (PA_u u) in
  let? (ps, r) :=
    (if INT_MAX - c1 <? 1 then None else
     let? (ps, r) :=
       (let? (ps2, c2) := conv_pieces2 (c1 + 1) (mkDir 0 0 (-1) false 111 11) (PA_u u) in
        Some ([] :: ps2 ++ [], c2)) in
     Some ([58] :: ps, r)) in
  Some ([] :: ps1 ++ ps, r).
Proof. intros. reflexivity. Qed.

Local Lemma lit_ok : forall c, 0 <= c <= 40100 -> (INT_MAX - c <? 1) = false.
Proof. intros c Hc. apply Z.ltb_ge. unfold INT_MAX. lia. Qed.

Local Lemma zlength_astr : zlength (repeat 65 (Z.to_nat GzPrintfArmS.ASTR_MAX)) = 40000.
Proof. unfold zlength. rewrite repeat_length, Z2Nat.id; [reflexivity | unfold GzPrintfArmS.ASTR_MAX; lia]. Qed.

 

Theorem pf48_pieces2_some : forall (k : N) a str wc, (k < 9)%N -> 0 <= a < 2^32 ->
  Forall (fun c => 0 < c < 256) str -> (length str <= 255)%nat -> 0 <= wc <= 40000 ->
  exists ps r, Printf_model2.printf_pieces2 (GzPrintfArmS.pf_fmt k) (GzPrintfArmS.pf_args k a str wc) = Some (ps, r)
               /\ 0 <= r <= 40000.
Proof.
  intros k a str wc Hk Ha Hstr Hlen Hwc.
  assert (Hs : 0 <= zlength str <= 255) by (unfold zlength; lia).
  assert (K : k = 0%N \/ k = 1%N \/ k = 2%N \/ k = 3%N \/ k = 4%N \/ k = 5%N \/ k = 6%N \/ k = 7%N \/ k = 8%N) by lia.
  destruct K as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]; cbn [GzPrintfArmS.pf_args].
  -  
    replace (GzPrintfArmS.pf_fmt 0) with [37; 100; 0] by (vm_compute; reflexivity). rewrite eq0.
    destruct (conv_i_some 0 0 0 (GzPrintfArmS.sx32 a)) as (ps1 & c1 & E1 & B1); [left; reflexivity | lia | lia |].
    rewrite E1. cbv beta iota. eexists; eexists; split; [reflexivity | lia].
  -  
    replace (GzPrintfArmS.pf_fmt 1) with [37; 117; 0] by (vm_compute; reflexivity). rewrite eq1.
    destruct (conv_u_some 0 0 0 117 a) as (ps1 & c1 & E1 & B1); [left; reflexivity | left; reflexivity | lia | lia |].
    rewrite E1. cbv beta iota. eexists; eexists; split; [reflexivity | lia].
  -  
    replace (GzPrintfArmS.pf_fmt 2) with [37; 120; 0] by (vm_compute; reflexivity). rewrite eq2.
    destruct (conv_u_some 0 0 0 120 a) as (ps1 & c1 & E1 & B1); [left; reflexivity | right; reflexivity | lia | lia |].
    rewrite E1. cbv beta iota. eexists; eexists; split; [reflexivity | lia].
  -  
    replace (GzPrintfArmS.pf_fmt 3) with [37; 115; 0] by (vm_compute; reflexivity). rewrite eq3.
    destruct (conv_s_some 0 str) as (ps1 & E1); [lia | lia |].
    rewrite E1. cbv beta iota. eexists; eexists; split; [reflexivity | lia].
  -  
    replace (GzPrintfArmS.pf_fmt 4) with [37; 99; 0] by (vm_compute; reflexivity). rewrite eq4.
    destruct (conv2_c_some 0 (Z.land a 255)) as (ps1 & E1); [lia |].
    rewrite E1. cbv beta iota. eexists; eexists; split; [reflexivity | lia].
  -  
    replace (GzPrintfArmS.pf_fmt 5) with [37; 108; 100; 124; 37; 53; 100; 124; 37; 45; 53; 100; 0]
      by (vm_compute; reflexivity). rewrite eq5.
    destruct (conv_li_some 0 (GzPrintfArmS.sx32 a)) as (ps1 & c1 & E1 & B1); [lia |]. rewrite E1. cbv beta iota.
    rewrite (lit_ok c1) by lia. cbv beta iota.
    destruct (conv_i_some (c1 + 1) 0 5 (Z.land (Z.shiftr a 8) 255)) as (ps2 & c2 & E2 & B2);
      [left; reflexivity | lia | lia |]. rewrite E2. cbv beta iota.
    rewrite (lit_ok c2) by lia. cbv beta iota.
    destruct (conv_i_some (c2 + 1) 8192 5 (Z.land (Z.shiftr a 16) 65535)) as (ps3 & c3 & E3 & B3);
      [right; reflexivity | lia | lia |]. rewrite E3. cbv beta iota.
    eexists; eexists; split; [reflexivity | lia].
  -  
    replace (GzPrintfArmS.pf_fmt 6) with [37; 46; 42; 115; 0] by (vm_compute; reflexivity). rewrite eq6.
    pose proof zlength_astr as HA.
    destruct (conv2_star_some 0 wc (repeat 65 (Z.to_nat GzPrintfArmS.ASTR_MAX))) as (ps1 & E1); [lia | lia | lia |].
    rewrite E1. cbv beta iota. eexists; eexists; split; [reflexivity | lia].
  -  
    replace (GzPrintfArmS.pf_fmt 7) with [37; 115; 37; 115; 0] by (vm_compute; reflexivity). rewrite eq7.
    destruct (conv_s_some 0 str) as (ps1 & E1); [lia | lia |]. rewrite E1. cbv beta iota.
    destruct (conv_s_some (0 + zlength str) str) as (ps2 & E2); [lia | lia |]. rewrite E2. cbv beta iota.
    eexists; eexists; split; [reflexivity | lia].
  -  
    replace (GzPrintfArmS.pf_fmt 8) with [37; 48; 56; 120; 58; 37; 111; 0] by (vm_compute; reflexivity). rewrite eq8.
    destruct (conv_u_some 0 65536 8 120 a) as (ps1 & c1 & E1 & B1); [right; reflexivity | right; reflexivity | lia | lia |].
    rewrite E1. cbv beta iota. rewrite (lit_ok c1) by lia. cbv beta iota.
    destruct (conv2_o_some (c1 + 1) a) as (ps2 & c2 & E2 & B2); [lia |]. rewrite E2. cbv beta iota.
    eexists; eexists; split; [reflexivity | lia].
Qed.

 
Corollary pf48_fmt6_r : forall a str wc, 0 <= wc <= 40000 ->
  exists ps, Printf_model2.printf_pieces2 (GzPrintfArmS.pf_fmt 6) (GzPrintfArmS.pf_args 6 a str wc) = Some (ps, wc).
Proof.
  intros a str wc Hwc. cbn [GzPrintfArmS.pf_args].
  replace (GzPrintfArmS.pf_fmt 6) with [37; 46; 42; 115; 0] by (vm_compute; reflexivity). rewrite eq6.
  pose proof zlength_astr as HA.
  destruct (conv2_star_some 0 wc (repeat 65 (Z.to_nat GzPrintfArmS.ASTR_MAX))) as (ps1 & E1); [lia | lia | lia |].
  rewrite E1. cbv beta iota. exists ([] :: ps1 ++ []). rewrite Z.add_0_l. reflexivity.
Qed.
