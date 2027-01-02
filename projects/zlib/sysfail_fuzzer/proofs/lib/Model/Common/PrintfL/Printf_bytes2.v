(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_model2.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation BYTES l := (Forall (fun c : Z => 0 <= c < 256) l).

 
Definition arg_bytes (a : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.parg) : Prop :=
  match a with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_s s => BYTES s | _ => True end.

 
 
 
Lemma Forall_firstn_B : forall n (l : list Z), BYTES l -> BYTES (firstn n l).
Proof.
  induction n as [|n IH]; intros l H; [constructor|].
  destruct l as [|x l]; [constructor|]. inversion H as [|? ? Hx Hl]; subst. cbn. constructor; [exact Hx| exact (IH l Hl)].
Qed.

Lemma Forall_skipn_B : forall n (l : list Z), BYTES l -> BYTES (skipn n l).
Proof.
  induction n as [|n IH]; intros l H; [exact H|].
  destruct l as [|x l]; [constructor|]. inversion H as [|? ? Hx Hl]; subst. cbn. exact (IH l Hl).
Qed.

Lemma zrepeat_bytes : forall c n, 0 <= c < 256 -> BYTES (zrepeat c n).
Proof.
  intros c n Hc. unfold zrepeat. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. subst. exact Hc.
Qed.

Lemma lit_run_bytes : forall s, BYTES s -> BYTES (lit_run s).
Proof.
  induction s as [|c s IH]; intros H; cbn; [constructor|].
  inversion H as [|? ? Hc Hs]; subst.
  destruct ((c =? 0) || (c =? 37)); [constructor| constructor; [exact Hc| exact (IH Hs)]].
Qed.

 
 
 
Lemma digits_aux_bytes : forall fuel base dig x acc, 0 < base ->
  (forall v, 0 <= v < base -> 0 <= dig v < 256) -> BYTES acc -> BYTES (digits_aux fuel base dig x acc).
Proof.
  induction fuel as [|fuel IH]; intros base dig x acc Hb Hd Ha; cbn; [exact Ha|].
  destruct (x =? 0); [exact Ha|].
  apply IH; [exact Hb| exact Hd|]. constructor; [apply Hd; apply Z.mod_pos_bound; exact Hb| exact Ha].
Qed.

Lemma dec_digits_bytes : forall x, BYTES (dec_digits x).
Proof. intros x. unfold dec_digits. apply digits_aux_bytes; [lia| intros v Hv; lia| constructor]. Qed.

Lemma oct_digits_bytes : forall x, BYTES (oct_digits x).
Proof. intros x. unfold oct_digits. apply digits_aux_bytes; [lia| intros v Hv; lia| constructor]. Qed.

 
Lemma log2_lt7 : forall a, 0 <= a < 128 -> Z.log2 a < 7.
Proof.
  intros a Ha. destruct (Z.eq_dec a 0) as [->|Na]; [reflexivity|].
  apply (proj1 (Z.log2_lt_pow2 a 7 ltac:(lia))). cbn. lia.
Qed.

Lemma lor_lt128 : forall a b, 0 <= a < 128 -> 0 <= b < 128 -> 0 <= Z.lor a b < 128.
Proof.
  intros a b Ha Hb. split; [apply Z.lor_nonneg; lia|].
  destruct (Z.eq_dec (Z.lor a b) 0) as [E|E]; [lia|].
  assert (P : 0 < Z.lor a b) by (pose proof (proj2 (Z.lor_nonneg a b) (conj (proj1 Ha) (proj1 Hb))); lia).
  apply (proj2 (Z.log2_lt_pow2 _ 7 P)). rewrite Z.log2_lor by lia.
  apply Z.max_lub_lt; apply log2_lt7; lia.
Qed.

 
Lemma land32_lt128 : forall t, 0 <= Z.land t 32 < 128.
Proof.
  intros t.
  assert (E : Z.land t 32 = Z.land (Z.land t (Z.ones 6)) 32)
    by (rewrite <- Z.land_assoc; reflexivity).
  rewrite Z.land_ones in E by lia.
  pose proof (Z.mod_pos_bound t (2 ^ 6) ltac:(cbn; lia)) as M.
  split; [apply Z.land_nonneg; right; lia|].
  rewrite E. destruct (Z.eq_dec (Z.land (t mod 2 ^ 6) 32) 0) as [Z0|Z0]; [lia|].
  assert (N : 0 <= Z.land (t mod 2 ^ 6) 32) by (apply Z.land_nonneg; right; lia).
  assert (P : 0 < Z.land (t mod 2 ^ 6) 32) by lia.
  apply (proj2 (Z.log2_lt_pow2 _ 7 P)).
  pose proof (Z.log2_land (t mod 2 ^ 6) 32 ltac:(lia) ltac:(lia)) as L.
  assert (L32 : Z.log2 32 = 5) by reflexivity. lia.
Qed.

Lemma xdigit_lt128 : forall v, 0 <= v < 16 -> 0 <= znth XDIGITS v < 128.
Proof.
  intros v Hv.
  assert (C : v = 0 \/ v = 1 \/ v = 2 \/ v = 3 \/ v = 4 \/ v = 5 \/ v = 6 \/ v = 7 \/ v = 8 \/ v = 9 \/ v = 10 \/ v = 11
              \/ v = 12 \/ v = 13 \/ v = 14 \/ v = 15) by lia.
  repeat destruct C as [C|C]; subst; split; vm_compute; first [reflexivity | intro X; discriminate X].
Qed.

Lemma hex_digits_bytes : forall t x, BYTES (hex_digits (Z.land t 32) x).
Proof.
  intros t x. unfold hex_digits. apply digits_aux_bytes; [lia| |constructor].
  intros v Hv. pose proof (lor_lt128 (znth XDIGITS v) (Z.land t 32) (xdigit_lt128 v Hv) (land32_lt128 t)). lia.
Qed.

 
 
 
Local Ltac split_ifs H :=
  repeat (cbv beta iota zeta in H;
          match type of H with
          | None = Some _ => discriminate H
          | context [if ?b then _ else _] => destruct b
          end).

Lemma pad_pieces_bytes : forall c w l fl ps, pad_pieces c w l fl = Some ps -> 0 <= c < 256 -> BYTES (concat ps).
Proof.
  intros c w l fl ps H Hc. unfold pad_pieces in H. split_ifs H.
  - injection H as <-. constructor.
  - injection H as <-. cbn. rewrite app_nil_r. exact (zrepeat_bytes c (w - l) Hc).
Qed.

Lemma tail_pieces_bytes : forall cnt fl w p prefix body ps r, tail_pieces cnt fl w p prefix body = Some (ps, r) ->
  BYTES prefix -> BYTES body -> BYTES (concat ps).
Proof.
  intros cnt fl w p prefix body ps r H HP HB. unfold tail_pieces in H. split_ifs H.
  destruct (pad_pieces 32 (Z.max w (zlength prefix + Z.max p (zlength body))) (zlength prefix + Z.max p (zlength body)) fl)
    as [p1|] eqn:E1; [|discriminate H].
  destruct (pad_pieces 48 (Z.max w (zlength prefix + Z.max p (zlength body))) (zlength prefix + Z.max p (zlength body))
              (Z.lxor fl ZERO_PAD)) as [p2|] eqn:E2; [|discriminate H].
  destruct (pad_pieces 48 (Z.max p (zlength body)) (zlength body) 0) as [p3|] eqn:E3; [|discriminate H].
  destruct (pad_pieces 32 (Z.max w (zlength prefix + Z.max p (zlength body))) (zlength prefix + Z.max p (zlength body))
              (Z.lxor fl LEFT_ADJ)) as [p4|] eqn:E4; [|discriminate H].
  injection H as <- _.
  repeat first [rewrite concat_app | progress cbn [concat]]. rewrite ?app_nil_r.
  repeat (apply Forall_app; split);
    first [exact HP | exact HB | eapply pad_pieces_bytes; [eassumption| lia]].
Qed.

Lemma int_pieces_bytes : forall cnt fl w p xp argi prefix body ps r,
  int_pieces cnt fl w p xp argi prefix body = Some (ps, r) -> BYTES prefix -> BYTES body -> BYTES (concat ps).
Proof.
  intros cnt fl w p xp argi prefix body ps r H HP HB. unfold int_pieces in H. split_ifs H;
    (eapply tail_pieces_bytes; [exact H| exact HP| first [exact HB| constructor]]).
Qed.

 
Local Ltac byte_side :=
  match goal with
  | |- Forall _ (dec_digits _) => apply dec_digits_bytes
  | |- Forall _ (hex_digits _ _) => apply hex_digits_bytes
  | |- Forall _ (oct_digits _) => apply oct_digits_bytes
  | |- Forall _ (firstn _ _) => apply Forall_firstn_B; assumption
  | |- Forall _ [_ mod 256] => constructor; [apply Z.mod_pos_bound; lia| constructor]
  | |- Forall _ [] => constructor
  | |- Forall _ (_ :: _) => repeat constructor; lia
  end.

Local Ltac close_conv H :=
  match type of H with
  | tail_pieces _ _ _ _ _ _ = Some _ => eapply tail_pieces_bytes; [exact H| byte_side| byte_side]
  | int_pieces _ _ _ _ _ _ _ _ = Some _ => eapply int_pieces_bytes; [exact H| byte_side| byte_side]
  end.

Lemma conv_pieces_bytes : forall cnt d a ps r, conv_pieces cnt d a = Some (ps, r) -> arg_bytes a -> BYTES (concat ps).
Proof.
  intros cnt d a ps r H HA. unfold conv_pieces in H.
  destruct a as [s|i|u|g|i|u]; cbn [arg_bytes] in HA; split_ifs H; close_conv H.
Qed.

Lemma conv_pieces2_bytes : forall cnt d a ps r, conv_pieces2 cnt d a = Some (ps, r) -> arg_bytes a -> BYTES (concat ps).
Proof.
  intros cnt d a ps r H HA. unfold conv_pieces2 in H. cbv beta iota zeta in H.
  destruct (d_t d =? 99).
  - destruct a as [s|i|u|g|i|u]; split_ifs H; close_conv H.
  - destruct (d_t d =? 111).
    + destruct a as [s|i|u|g|i|u]; split_ifs H; close_conv H.
    + exact (conv_pieces_bytes _ _ _ _ _ H HA).
Qed.

 
 
 
Lemma parse_flags_rest : forall s fl, BYTES s -> BYTES (snd (parse_flags s fl)).
Proof.
  induction s as [|c s IH]; intros fl H; cbn; [constructor|].
  inversion H as [|? ? Hc Hs]; subst.
  destruct (flag_bit c); cbn [snd]; [exact (IH _ Hs)| exact H].
Qed.

Lemma getint_rest : forall s i w s', getint s i = Some (w, s') -> BYTES s -> BYTES s'.
Proof.
  induction s as [|c s IH]; intros i w s' E H; cbn in E.
  - injection E as _ <-. exact H.
  - inversion H as [|? ? Hc Hs]; subst.
    destruct (is_digit c).
    + destruct ((214748364 <? i) || (INT_MAX - 10 * i <? c - 48)); [discriminate E| exact (IH _ _ _ E Hs)].
    + injection E as _ <-. exact H.
Qed.

Lemma parse_dir_rest : forall s d s3, parse_dir s = Some (d, s3) -> BYTES s -> BYTES s3.
Proof.
  intros s d s3 E H. unfold parse_dir in E. cbv beta iota zeta in E.
  match type of E with context [if ?b then None else _] => destruct b; [discriminate E|] end.
  cbv beta iota in E.
  destruct (parse_flags s 0) as [fl s1] eqn:PF.
  pose proof (parse_flags_rest s 0 H) as H1. rewrite PF in H1. cbn [snd] in H1.
  destruct s1 as [|c1 s1']; [discriminate E|]. cbv beta iota in E.
  destruct (c1 =? 42); [discriminate E|].
  destruct (getint (c1 :: s1') 0) as [[w s2]|] eqn:G; [|discriminate E].
  pose proof (getint_rest _ _ _ _ G H1) as H2.
  destruct s2 as [|c2 s2']; [discriminate E|]. inversion H2 as [|? ? Hc2 H2']; subst.
  destruct (c2 =? 46); cbv beta iota in E.
  - destruct s2' as [|c3 s3']; [discriminate E|]. cbv beta iota in E.
    destruct (c3 =? 42); [discriminate E|].
    destruct (getint (c3 :: s3') 0) as [[p s3x]|] eqn:G2; [|discriminate E].
    pose proof (getint_rest _ _ _ _ G2 H2') as H3. cbv beta iota in E.
    destruct (conv_state s3x) as [[[ty ps] n]|]; [|discriminate E].
    injection E as _ <-. exact (Forall_skipn_B _ _ H3).
  - destruct (conv_state (c2 :: s2')) as [[[ty ps] n]|]; [|discriminate E].
    injection E as _ <-. exact (Forall_skipn_B _ _ H2).
Qed.

Lemma parse_dir_new_rest : forall s d st s3, parse_dir_new s = Some (d, st, s3) -> BYTES s -> BYTES s3.
Proof.
  intros s d st s3 E H. unfold parse_dir_new in E. cbv beta iota zeta in E.
  match type of E with context [if ?b then None else _] => destruct b; [discriminate E|] end.
  cbv beta iota in E.
  destruct (parse_flags s 0) as [fl s1] eqn:PF.
  pose proof (parse_flags_rest s 0 H) as H1. rewrite PF in H1. cbn [snd] in H1.
  destruct s1 as [|c1 s1']; [discriminate E|]. cbv beta iota in E.
  destruct (c1 =? 42); [discriminate E|].
  destruct (getint (c1 :: s1') 0) as [[w s2]|] eqn:G; [|discriminate E].
  pose proof (getint_rest _ _ _ _ G H1) as H2.
  destruct s2 as [|c2 s2']; [discriminate E|]. inversion H2 as [|? ? Hc2 H2']; subst.
  destruct (c2 =? 46); cbv beta iota in E.
  - destruct s2' as [|c3 s3']; [discriminate E|]. cbv beta iota in E.
    inversion H2' as [|? ? Hc3 H3']; subst.
    destruct (c3 =? 42); cbv beta iota in E.
    + assert (Hs : forall q, (match s3' with
                              | c4 :: c5 :: _ => if is_digit c4 && (c5 =? 36) then None else Some (0, true, true, s3')
                              | _ => Some (0, true, true, s3')
                              end) = Some q -> q = (0, true, true, s3')).
      { intros q Eq. destruct s3' as [|c4 [|c5 s5]]; try (injection Eq as <-; reflexivity).
        destruct (is_digit c4 && (c5 =? 36)); [discriminate Eq| injection Eq as <-; reflexivity]. }
      destruct (match s3' with
                | c4 :: c5 :: _ => if is_digit c4 && (c5 =? 36) then None else Some (0, true, true, s3')
                | _ => Some (0, true, true, s3')
                end) as [q|] eqn:Q; [|discriminate E].
      rewrite (Hs q eq_refl) in E. cbv beta iota in E.
      destruct (conv_state2 s3') as [[[ty ps] n]|]; [|discriminate E].
      injection E as _ _ <-. exact (Forall_skipn_B _ _ H3').
    + destruct (getint (c3 :: s3') 0) as [[p s3x]|] eqn:G2; [|discriminate E].
      pose proof (getint_rest _ _ _ _ G2 H2') as H3. cbv beta iota in E.
      destruct (conv_state2 s3x) as [[[ty ps] n]|]; [|discriminate E].
      injection E as _ _ <-. exact (Forall_skipn_B _ _ H3).
  - destruct (conv_state2 (c2 :: s2')) as [[[ty ps] n]|]; [|discriminate E].
    injection E as _ _ <-. exact (Forall_skipn_B _ _ H2).
Qed.

 
 
 
Lemma printf_pieces_loop2_bytes : forall fuel s args cnt ps r,
  printf_pieces_loop2 fuel s args cnt = Some (ps, r) -> BYTES s -> Forall arg_bytes args -> BYTES (concat ps).
Proof.
  induction fuel as [|fuel IH]; intros s args cnt ps r E Hs Ha; [discriminate E|].
  destruct s as [|c s0]; [discriminate E|]. cbn [printf_pieces_loop2] in E. cbv beta iota zeta in E.
  destruct (c =? 0); [injection E as <- _; constructor|].
  pose proof (Forall_skipn_B (Datatypes.length (lit_run (c :: s0))) _ Hs) as H1.
  destruct (skipn (Datatypes.length (lit_run (c :: s0))) (c :: s0)) as [|c1 s2] eqn:SK; [discriminate E|].
  cbv beta iota in E. inversion H1 as [|? ? Hc1 H2]; subst.
  destruct ((c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end); [discriminate E|].
  destruct (0 <? zlength (lit_run (c :: s0))).
  - destruct (INT_MAX - cnt <? zlength (lit_run (c :: s0))); [discriminate E|].
    destruct (printf_pieces_loop2 fuel (c1 :: s2) args (cnt + zlength (lit_run (c :: s0)))) as [[ps' r']|] eqn:L;
      [|discriminate E].
    injection E as <- _. cbn [concat]. apply Forall_app. split; [exact (lit_run_bytes _ Hs)|].
    exact (IH _ _ _ _ _ L H1 Ha).
  - destruct (parse_dir s2) as [[d s3]|] eqn:P.
    + destruct args as [|a args']; [discriminate E|]. inversion Ha as [|? ? Ha1 Ha']; subst.
      destruct (conv_pieces cnt d a) as [[ps1 cnt']|] eqn:C; [|discriminate E].
      destruct (printf_pieces_loop2 fuel s3 args' cnt') as [[ps' r']|] eqn:L; [|discriminate E].
      injection E as <- _. cbn [concat app]. rewrite concat_app. apply Forall_app. split.
      * exact (conv_pieces_bytes _ _ _ _ _ C Ha1).
      * exact (IH _ _ _ _ _ L (parse_dir_rest _ _ _ P H2) Ha').
    + destruct (parse_dir_new s2) as [[[d [|]] s3]|] eqn:P2; [| |discriminate E].
      * destruct args as [|a0 [|a args']]; [discriminate E| |].
        { destruct a0; discriminate E. }
        destruct a0 as [| pv | | | |]; try discriminate E.
        inversion Ha as [|? ? _ Ha0]; subst. inversion Ha0 as [|? ? Ha1 Ha']; subst.
        destruct (conv_pieces2 cnt (star_dir d pv) a) as [[ps1 cnt']|] eqn:C; [|discriminate E].
        destruct (printf_pieces_loop2 fuel s3 args' cnt') as [[ps' r']|] eqn:L; [|discriminate E].
        injection E as <- _. cbn [concat app]. rewrite concat_app. apply Forall_app. split.
        -- exact (conv_pieces2_bytes _ _ _ _ _ C Ha1).
        -- exact (IH _ _ _ _ _ L (parse_dir_new_rest _ _ _ _ P2 H2) Ha').
      * destruct args as [|a args']; [discriminate E|]. inversion Ha as [|? ? Ha1 Ha']; subst.
        destruct (conv_pieces2 cnt d a) as [[ps1 cnt']|] eqn:C; [|discriminate E].
        destruct (printf_pieces_loop2 fuel s3 args' cnt') as [[ps' r']|] eqn:L; [|discriminate E].
        injection E as <- _. cbn [concat app]. rewrite concat_app. apply Forall_app. split.
        -- exact (conv_pieces2_bytes _ _ _ _ _ C Ha1).
        -- exact (IH _ _ _ _ _ L (parse_dir_new_rest _ _ _ _ P2 H2) Ha').
Qed.

 
 
 
Local Ltac split_all H :=
  repeat (cbv beta iota zeta in H;
          match type of H with
          | None = Some _ => discriminate H
          | context [if ?b then _ else _] => let C := fresh "C" in destruct b eqn:C
          | context [match ?x with Some _ => _ | None => _ end] => destruct x
          end).

Lemma tail_pieces_cnt : forall cnt fl w p prefix body ps r, tail_pieces cnt fl w p prefix body = Some (ps, r) ->
  cnt <= r <= INT_MAX.
Proof.
  intros cnt fl w p prefix body ps r H. unfold tail_pieces in H. split_all H.
  injection H as _ <-.
  repeat match goal with C : (_ <? _) = false |- _ => apply Z.ltb_ge in C end.
  unfold zlength in *. lia.
Qed.

Lemma int_pieces_cnt : forall cnt fl w p xp argi prefix body ps r,
  int_pieces cnt fl w p xp argi prefix body = Some (ps, r) -> cnt <= r <= INT_MAX.
Proof.
  intros cnt fl w p xp argi prefix body ps r H. unfold int_pieces in H. split_ifs H; exact (tail_pieces_cnt _ _ _ _ _ _ _ _ H).
Qed.

Local Ltac close_cnt H :=
  match type of H with
  | tail_pieces _ _ _ _ _ _ = Some _ => exact (tail_pieces_cnt _ _ _ _ _ _ _ _ H)
  | int_pieces _ _ _ _ _ _ _ _ = Some _ => exact (int_pieces_cnt _ _ _ _ _ _ _ _ _ _ H)
  end.

Lemma conv_pieces_cnt : forall cnt d a ps r, conv_pieces cnt d a = Some (ps, r) -> cnt <= r <= INT_MAX.
Proof.
  intros cnt d a ps r H. unfold conv_pieces in H. destruct a as [s|i|u|g|i|u]; split_ifs H; close_cnt H.
Qed.

Lemma conv_pieces2_cnt : forall cnt d a ps r, conv_pieces2 cnt d a = Some (ps, r) -> cnt <= r <= INT_MAX.
Proof.
  intros cnt d a ps r H. unfold conv_pieces2 in H. cbv beta iota zeta in H.
  destruct (d_t d =? 99).
  - destruct a as [s|i|u|g|i|u]; split_ifs H; close_cnt H.
  - destruct (d_t d =? 111).
    + destruct a as [s|i|u|g|i|u]; split_ifs H; close_cnt H.
    + exact (conv_pieces_cnt _ _ _ _ _ H).
Qed.

Lemma printf_pieces_loop2_cnt : forall fuel s args cnt ps r,
  printf_pieces_loop2 fuel s args cnt = Some (ps, r) -> 0 <= cnt <= INT_MAX -> cnt <= r <= INT_MAX.
Proof.
  induction fuel as [|fuel IH]; intros s args cnt ps r E Hc; [discriminate E|].
  destruct s as [|c s0]; [discriminate E|]. cbn [printf_pieces_loop2] in E. cbv beta iota zeta in E.
  destruct (c =? 0); [injection E as _ <-; lia|].
  destruct (skipn (Datatypes.length (lit_run (c :: s0))) (c :: s0)) as [|c1 s2]; [discriminate E|].
  cbv beta iota in E.
  destruct ((c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end); [discriminate E|].
  destruct (0 <? zlength (lit_run (c :: s0))).
  - destruct (INT_MAX - cnt <? zlength (lit_run (c :: s0))) eqn:C; [discriminate E|]. apply Z.ltb_ge in C.
    destruct (printf_pieces_loop2 fuel (c1 :: s2) args (cnt + zlength (lit_run (c :: s0)))) as [[ps' r']|] eqn:L;
      [|discriminate E].
    injection E as _ <-.
    assert (Z0 : 0 <= zlength (lit_run (c :: s0))) by (unfold zlength; lia).
    assert (Hc' : 0 <= cnt + zlength (lit_run (c :: s0)) <= INT_MAX) by lia.
    pose proof (IH _ _ _ _ _ L Hc') as R. lia.
  - destruct (parse_dir s2) as [[d s3]|].
    + destruct args as [|a args']; [discriminate E|].
      destruct (conv_pieces cnt d a) as [[ps1 cnt']|] eqn:Cv; [|discriminate E].
      destruct (printf_pieces_loop2 fuel s3 args' cnt') as [[ps' r']|] eqn:L; [|discriminate E].
      injection E as _ <-. pose proof (conv_pieces_cnt _ _ _ _ _ Cv) as K.
      assert (Hc' : 0 <= cnt' <= INT_MAX) by lia. pose proof (IH _ _ _ _ _ L Hc') as R. lia.
    + destruct (parse_dir_new s2) as [[[d [|]] s3]|]; [| |discriminate E].
      * destruct args as [|a0 [|a args']]; [discriminate E| destruct a0; discriminate E|].
        destruct a0 as [| pv | | | |]; try discriminate E.
        destruct (conv_pieces2 cnt (star_dir d pv) a) as [[ps1 cnt']|] eqn:Cv; [|discriminate E].
        destruct (printf_pieces_loop2 fuel s3 args' cnt') as [[ps' r']|] eqn:L; [|discriminate E].
        injection E as _ <-. pose proof (conv_pieces2_cnt _ _ _ _ _ Cv) as K.
        assert (Hc' : 0 <= cnt' <= INT_MAX) by lia. pose proof (IH _ _ _ _ _ L Hc') as R. lia.
      * destruct args as [|a args']; [discriminate E|].
        destruct (conv_pieces2 cnt d a) as [[ps1 cnt']|] eqn:Cv; [|discriminate E].
        destruct (printf_pieces_loop2 fuel s3 args' cnt') as [[ps' r']|] eqn:L; [|discriminate E].
        injection E as _ <-. pose proof (conv_pieces2_cnt _ _ _ _ _ Cv) as K.
        assert (Hc' : 0 <= cnt' <= INT_MAX) by lia. pose proof (IH _ _ _ _ _ L Hc') as R. lia.
Qed.

 
Theorem printf_pieces2_r_max :
  forall (fmt : list Z) (args : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.parg)
         (ps : list (list Z)) (r : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model2.printf_pieces2 fmt args = Some (ps, r) ->
  0 <= r <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.FmtFp.INT_MAX.
Proof.
  intros fmt args ps r E.
  pose proof (printf_pieces_loop2_cnt _ _ _ _ _ _ E ltac:(unfold INT_MAX; lia)) as R. lia.
Qed.

 
Theorem printf_pieces2_bytes :
  forall (fmt : list Z) (args : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.parg)
         (ps : list (list Z)) (r : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model2.printf_pieces2 fmt args = Some (ps, r) ->
  Forall (fun c => 0 <= c < 256) fmt ->
  Forall (fun a => match a with
                   | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_s s => Forall (fun c => 0 <= c < 256) s
                   | _ => True
                   end) args ->
  Forall (fun c => 0 <= c < 256) (concat ps).
Proof.
  intros fmt args ps r E Hf Ha. exact (printf_pieces_loop2_bytes _ _ _ _ _ _ E Hf Ha).
Qed.
