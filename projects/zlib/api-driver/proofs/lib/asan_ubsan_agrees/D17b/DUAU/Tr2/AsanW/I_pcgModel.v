(*                      (                     , owner;                    /       ; VSN gap walk from DUA CalleeSnp6aP, 47 AU twins missing; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/I_pcgModel.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                                 (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0; word sweep of its d_ words on both ELFs (                    ;                   ): 0 EQUAL, 0 RELOC (same-named symbol + offset), 0 DIFFERENT, 0 BSS, 0 without size. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                        (                    ,                C3; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/AsanW/I_pcgModel.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/AsanW/I_pcgModel.v (0 replay
   lines), unchanged: no image address (214748364 = INT_MAX / 10). Same names. *)
(* mmap-port ((d), printf_common on ASan): the shape of a directive Common/PrintfL parses, as ASan's printf_common
   walks it: the flags (musl's flag set, the same six characters as ASan's "'-+ #0"), the width digits, an optional
   precision ('.' and digits), at most two 'l's, the conversion character, each digit run worth at most INT_MAX; and
   what conv_pieces says about the argument (a %s takes a string, every other conversion one of d i u x X). Pure. NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import I_atoll.
Import ListNotations.
Open Scope Z_scope.

Definition is_flagc (c : Z) : bool := match flag_bit c with Some _ => true | None => false end.
Fixpoint flag_run (s : list Z) : list Z :=
  match s with [] => [] | c :: s' => if is_flagc c then c :: flag_run s' else [] end.
Fixpoint dig_run (s : list Z) : list Z :=
  match s with [] => [] | c :: s' => if is_digit c then c :: dig_run s' else [] end.

Lemma parse_flags_run : forall s fl, snd (parse_flags s fl) = skipn (length (flag_run s)) s.
Proof.
  induction s as [|c s IH]; intros fl; cbn [parse_flags flag_run]; [reflexivity|].
  unfold is_flagc. destruct (flag_bit c); cbn [length skipn snd]; [apply IH | reflexivity].
Qed.

Lemma getint_run : forall s i v s', getint s i = Some (v, s') -> 0 <= i <= INT_MAX ->
  s' = skipn (length (dig_run s)) s /\ v = dval i (dig_run s) /\ 0 <= v <= INT_MAX.
Proof.
  induction s as [|c s IH]; intros i v s' H Hi; cbn [getint dig_run] in *.
  - injection H as <- <-. cbn. split; [reflexivity|]. split; [reflexivity | lia].
  - destruct (is_digit c) eqn:D.
    + destruct ((214748364 <? i) || (INT_MAX - 10 * i <? c - 48)) eqn:O; [discriminate|].
      apply orb_false_iff in O. destruct O as [O1 O2]. apply Z.ltb_ge in O1, O2.
      unfold is_digit in D. apply andb_true_iff in D. destruct D as [D1 D2]. apply Z.leb_le in D1, D2.
      destruct (IH _ _ _ H ltac:(unfold INT_MAX in *; lia)) as (E & V & B).
      cbn [length skipn dval]. split; [exact E|]. split; [exact V | exact B].
    + injection H as <- <-. cbn. split; [reflexivity|]. split; [reflexivity | lia].
Qed.

Lemma dig_run_digits : forall s, Forall (fun d => 48 <= d <= 57) (dig_run s).
Proof.
  induction s as [|c s IH]; cbn [dig_run]; [constructor|]. destruct (is_digit c) eqn:D; [|constructor].
  constructor; [|exact IH]. unfold is_digit in D. apply andb_true_iff in D. destruct D as [D1 D2]. apply Z.leb_le in D1, D2. lia.
Qed.

Lemma dig_run_stop : forall s c r, skipn (length (dig_run s)) s = c :: r -> is_digit c = false.
Proof.
  induction s as [|c0 s IH]; intros c r H; cbn [dig_run] in H; [discriminate|].
  destruct (is_digit c0) eqn:D; cbn [length skipn] in H; [exact (IH _ _ H)|]. injection H as <- <-. exact D.
Qed.

Lemma flag_run_stop : forall s c r, skipn (length (flag_run s)) s = c :: r -> is_flagc c = false.
Proof.
  induction s as [|c0 s IH]; intros c r H; cbn [flag_run] in H; [discriminate|].
  destruct (is_flagc c0) eqn:D; cbn [length skipn] in H; [exact (IH _ _ H)|]. injection H as <- <-. exact D.
Qed.

Lemma flag_run_flags : forall s, Forall (fun c => is_flagc c = true) (flag_run s).
Proof.
  induction s as [|c s IH]; cbn [flag_run]; [constructor|]. destruct (is_flagc c) eqn:D; [constructor; assumption | constructor].
Qed.

Lemma flag_run_app : forall s, s = flag_run s ++ skipn (length (flag_run s)) s.
Proof.
  induction s as [|c s IH]; cbn [flag_run]; [reflexivity|]. destruct (is_flagc c); cbn [length skipn app]; [f_equal; exact IH | reflexivity].
Qed.

Lemma dig_run_app : forall s, s = dig_run s ++ skipn (length (dig_run s)) s.
Proof.
  induction s as [|c s IH]; cbn [dig_run]; [reflexivity|]. destruct (is_digit c); cbn [length skipn app]; [f_equal; exact IH | reflexivity].
Qed.

(** the type suffix: one conversion character, or 'l' and one, or "ll" and one *)
Definition conv_ok (u : list Z) (ty : Z) (n : nat) (t : Z) : Prop :=
  (n = 1%nat /\ exists r, u = t :: r /\ t <> 108 /\ conv_type t = Some ty)
  \/ (n = 2%nat /\ exists r, u = 108 :: t :: r /\ t <> 108 /\ conv_type_l t = Some ty)
  \/ (n = 3%nat /\ exists r, u = 108 :: 108 :: t :: r /\ conv_type_ll t = Some ty).

Lemma conv_state_ok : forall u ty ps n, conv_state u = Some (ty, ps, n) -> conv_ok u ty n (nth (n - 1) u 0).
Proof.
  intros u ty ps n H. unfold conv_state in H. destruct u as [|t u]; [discriminate|].
  destruct (t =? 108) eqn:E1.
  - apply Z.eqb_eq in E1. subst t. destruct u as [|t2 u]; [discriminate|]. destruct (t2 =? 108) eqn:E2.
    + apply Z.eqb_eq in E2. subst t2. destruct u as [|t3 u]; [discriminate|].
      destruct (conv_type_ll t3) eqn:C; cbn in H; [|discriminate]. injection H as <- <- <-. cbn [nth Nat.sub].
      right; right. split; [reflexivity|]. exists u. split; [reflexivity | exact C].
    + destruct (conv_type_l t2) eqn:C; cbn in H; [|discriminate]. injection H as <- <- <-. apply Z.eqb_neq in E2. cbn [nth Nat.sub].
      right; left. split; [reflexivity|]. exists u. split; [reflexivity|]. split; [lia | exact C].
  - destruct (conv_type t) eqn:C; cbn in H; [|discriminate]. injection H as <- <- <-. apply Z.eqb_neq in E1. cbn [nth Nat.sub].
    left. split; [reflexivity|]. exists u. split; [reflexivity|]. split; [lia | exact C].
Qed.

(** the directive after the '%' *)
Definition dir_shape (s : list Z) (d : dir) (s3 : list Z) : Prop :=
  let fl := flag_run s in let s1 := skipn (length fl) s in
  let wd := dig_run s1 in let s2 := skipn (length wd) s1 in
  (exists c1 r1, s1 = c1 :: r1 /\ c1 <> 42)
  /\ dval 0 wd <= INT_MAX /\ d_w d = dval 0 wd
  /\ exists c2 r2, s2 = c2 :: r2 /\
     ((c2 = 46 /\ (exists c3 r3, r2 = c3 :: r3 /\ c3 <> 42) /\
       let pd := dig_run r2 in let u := skipn (length pd) r2 in
       dval 0 pd <= INT_MAX /\ d_xp d = true /\ d_p d = dval 0 pd /\
       exists n, conv_ok u (d_ty d) n (d_t d) /\ s3 = skipn n u)
      \/ (c2 <> 46 /\ d_xp d = false /\ d_p d = -1 /\
          exists n, conv_ok s2 (d_ty d) n (d_t d) /\ s3 = skipn n s2)).

Lemma parse_dir_shape : forall s d s3, parse_dir s = Some (d, s3) -> dir_shape s d s3.
Proof.
  intros s d s3 H. unfold parse_dir in H.
  match type of H with context [if ?b then None else _] => destruct b; [discriminate|] end.
  destruct (parse_flags s 0) as [fl s1] eqn:PF.
  pose proof (parse_flags_run s 0) as PR. rewrite PF in PR. cbn [snd] in PR. subst s1.
  unfold dir_shape. cbv zeta.
  destruct (skipn (length (flag_run s)) s) as [|c1 r1] eqn:S1; [discriminate|].
  destruct (c1 =? 42) eqn:E42; [discriminate|]. apply Z.eqb_neq in E42.
  destruct (getint (c1 :: r1) 0) as [[w s2]|] eqn:GI; cbn in H; [|discriminate].
  destruct (getint_run _ _ _ _ GI ltac:(unfold INT_MAX; lia)) as (E2 & V2 & B2). subst s2.
  split; [exists c1, r1; split; [reflexivity | exact E42]|].
  destruct (skipn (length (dig_run (c1 :: r1))) (c1 :: r1)) as [|c2 r2] eqn:S2; [discriminate|].
  destruct (c2 =? 46) eqn:E46.
  - apply Z.eqb_eq in E46. subst c2. destruct r2 as [|c3 r3] eqn:R2; [discriminate|].
    destruct (c3 =? 42) eqn:E42b; [discriminate|]. apply Z.eqb_neq in E42b.
    destruct (getint (c3 :: r3) 0) as [[p s4]|] eqn:GP; cbn in H; [|discriminate].
    destruct (getint_run _ _ _ _ GP ltac:(unfold INT_MAX; lia)) as (E4 & V4 & B4). subst s4.
    destruct (conv_state (skipn (length (dig_run (c3 :: r3))) (c3 :: r3))) as [[[ty ps] n]|] eqn:CS; cbn in H; [|discriminate].
    injection H as <- <-. cbn [d_w d_p d_xp d_t d_ty].
    split; [lia|]. split; [exact V2|]. exists 46, (c3 :: r3). split; [reflexivity|]. left.
    split; [reflexivity|]. split; [exists c3, r3; split; [reflexivity | exact E42b]|].
    split; [lia|]. split; [reflexivity|]. split; [exact V4|].
    exists n. split; [exact (conv_state_ok _ _ _ _ CS) | reflexivity].
  - apply Z.eqb_neq in E46.
    destruct (conv_state (c2 :: r2)) as [[[ty ps] n]|] eqn:CS; cbn in H; [|discriminate].
    injection H as <- <-. cbn [d_w d_p d_xp d_t d_ty].
    split; [lia|]. split; [exact V2|]. exists c2, r2. split; [reflexivity|]. right.
    split; [exact E46|]. split; [reflexivity|]. split; [reflexivity|].
    exists n. split; [exact (conv_state_ok _ _ _ _ CS) | reflexivity].
Qed.

(** what conv_pieces needs of the argument: a %s takes a string; every other conversion an integer type *)
Definition int_ty (ty : Z) : Prop := ty = T_INT \/ ty = T_UINT \/ ty = T_LONG \/ ty = T_LLONG \/ ty = T_ULONG \/ ty = T_ULLONG.

Lemma conv_pieces_arg : forall cnt d a r, conv_pieces cnt d a = Some r ->
  (d_ty d = T_PTR /\ exists s, a = PA_s s) \/ (int_ty (d_ty d) /\ (forall s, a <> PA_s s)).
Proof.
  intros cnt d a r H. unfold conv_pieces in H. unfold int_ty.
  destruct a as [s|i|u|g|i|u]; cbv zeta in H.
  - destruct (negb (d_ty d =? T_PTR)) eqn:E; [discriminate|]. left. apply negb_false_iff, Z.eqb_eq in E. eauto.
  - destruct (negb (d_ty d =? T_INT)) eqn:E; [discriminate|]. right. apply negb_false_iff, Z.eqb_eq in E.
    split; [tauto | intros s; discriminate].
  - destruct (negb (d_ty d =? T_UINT)) eqn:E; [discriminate|]. right. apply negb_false_iff, Z.eqb_eq in E.
    split; [tauto | intros s; discriminate].
  - discriminate.
  - destruct (negb ((d_ty d =? T_LONG) || (d_ty d =? T_LLONG))) eqn:E; [discriminate|]. right.
    apply negb_false_iff, orb_true_iff in E. split; [|intros s; discriminate].
    destruct E as [E|E]; apply Z.eqb_eq in E; tauto.
  - destruct (negb ((d_ty d =? T_ULONG) || (d_ty d =? T_ULLONG))) eqn:E; [discriminate|]. right.
    apply negb_false_iff, orb_true_iff in E. split; [|intros s; discriminate].
    destruct E as [E|E]; apply Z.eqb_eq in E; tauto.
Qed.

Ltac ct_cases H :=
  repeat match type of H with context [if ?b then _ else _] => let E := fresh "E" in destruct b eqn:E end;
  try discriminate H; injection H as <-;
  repeat match goal with E : (_ || _)%bool = true |- _ => apply orb_true_iff in E; destruct E as [E|E] end;
  repeat match goal with E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end.

Lemma conv_type_some : forall t ty, conv_type t = Some ty ->
  (t = 115 /\ ty = T_PTR) \/ ((t = 100 \/ t = 105) /\ ty = T_INT) \/ ((t = 117 \/ t = 120 \/ t = 88) /\ ty = T_UINT)
  \/ ty = T_DBL.
Proof. intros t ty H. unfold conv_type in H. ct_cases H; subst; tauto. Qed.
Lemma conv_type_l_some : forall t ty, conv_type_l t = Some ty ->
  ((t = 100 \/ t = 105) /\ ty = T_LONG) \/ ((t = 117 \/ t = 120 \/ t = 88) /\ ty = T_ULONG).
Proof. intros t ty H. unfold conv_type_l in H. ct_cases H; subst; tauto. Qed.
Lemma conv_type_ll_some : forall t ty, conv_type_ll t = Some ty ->
  ((t = 100 \/ t = 105) /\ ty = T_LLONG) \/ ((t = 117 \/ t = 120 \/ t = 88) /\ ty = T_ULLONG).
Proof. intros t ty H. unfold conv_type_ll in H. ct_cases H; subst; tauto. Qed.

(** the conversion characters a successful conv_pieces leaves: s alone (T_PTR), or d i u x X *)
Definition sconvc (t : Z) : Prop := t = 115.
Definition iconvc (t : Z) : Prop := t = 100 \/ t = 105 \/ t = 117 \/ t = 120 \/ t = 88.

Lemma conv_ok_char : forall u ty n t cnt d a r, conv_ok u ty n t -> d_ty d = ty -> conv_pieces cnt d a = Some r ->
  (ty = T_PTR /\ n = 1%nat /\ sconvc t) \/ (ty <> T_PTR /\ iconvc t).
Proof.
  intros u ty n t cnt d a r C Ety P. unfold sconvc, iconvc.
  destruct (conv_pieces_arg _ _ _ _ P) as [[Ep _] | [Ep _]]; rewrite Ety in Ep.
  - left. split; [exact Ep|].
    destruct C as [(-> & r0 & _ & _ & CT) | [(-> & r0 & _ & _ & CT) | (-> & r0 & _ & CT)]].
    + split; [reflexivity|]. apply conv_type_some in CT. unfold T_PTR, T_INT, T_UINT, T_DBL in *. lia.
    + exfalso. apply conv_type_l_some in CT. unfold T_PTR, T_LONG, T_ULONG in *. lia.
    + exfalso. apply conv_type_ll_some in CT. unfold T_PTR, T_LLONG, T_ULLONG in *. lia.
  - right. unfold int_ty in Ep. split; [unfold T_INT, T_UINT, T_LONG, T_LLONG, T_ULONG, T_ULLONG, T_PTR in *; lia|].
    destruct C as [(-> & r0 & _ & _ & CT) | [(-> & r0 & _ & _ & CT) | (-> & r0 & _ & CT)]].
    + apply conv_type_some in CT. unfold T_INT, T_UINT, T_LONG, T_LLONG, T_ULONG, T_ULLONG, T_PTR, T_DBL in *. lia.
    + apply conv_type_l_some in CT. lia.
    + apply conv_type_ll_some in CT. lia.
Qed.

(** the flag characters: ' ' '#' '\'' '+' '-' '0' *)
Lemma flagc_cases : forall c, is_flagc c = true -> c = 32 \/ c = 35 \/ c = 39 \/ c = 43 \/ c = 45 \/ c = 48.
Proof.
  intros c H. unfold is_flagc, flag_bit in H.
  destruct ((32 <=? c) && (c <? 64) && negb (Z.land FLAGMASK (Z.shiftl 1 (c - 32)) =? 0)) eqn:E; [|discriminate].
  apply andb_true_iff in E. destruct E as [E1 E2]. apply andb_true_iff in E1. destruct E1 as [E0 E1].
  apply Z.leb_le in E0. apply Z.ltb_lt in E1.
  assert (Hr : 32 <= c < 64) by lia. clear H E0 E1.
  assert (forall k, 0 <= k < 32 -> c = 32 + k -> negb (Z.land FLAGMASK (Z.shiftl 1 (c - 32)) =? 0) = true ->
            c = 32 \/ c = 35 \/ c = 39 \/ c = 43 \/ c = 45 \/ c = 48) as HK.
  { intros k Hk -> HB. replace (32 + k - 32) with k in HB by lia.
    assert (Hk' : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/
                  k = 12 \/ k = 13 \/ k = 14 \/ k = 15 \/ k = 16 \/ k = 17 \/ k = 18 \/ k = 19 \/ k = 20 \/ k = 21 \/ k = 22 \/
                  k = 23 \/ k = 24 \/ k = 25 \/ k = 26 \/ k = 27 \/ k = 28 \/ k = 29 \/ k = 30 \/ k = 31) by lia.
    repeat (destruct Hk' as [-> | Hk']; [vm_compute in HB; first [discriminate | lia] |]). subst k. vm_compute in HB. discriminate. }
  apply (HK (c - 32)); [lia | lia | exact E2].
Qed.

(** a digit run over flags then [s1]: its value is at most that of [s1]'s own digit run (the only digit flag is '0'),
    and the byte after it is a flag or the byte after [s1]'s run *)
Lemma dval_dig_run_flags : forall fl s1, Forall (fun c => is_flagc c = true) fl ->
  dval 0 (dig_run (fl ++ s1)) <= dval 0 (dig_run s1).
Proof.
  induction fl as [|f fl IH]; intros s1 HF; cbn [app dig_run]; [lia|].
  inversion HF as [|? ? Hf HF']; subst.
  destruct (is_digit f) eqn:D.
  - destruct (flagc_cases _ Hf) as [E|[E|[E|[E|[E|E]]]]]; subst f; try (cbv in D; discriminate).
    cbn [dval]. replace (10 * 0 + (48 - 48)) with 0 by lia. exact (IH _ HF').
  - cbn [dval]. apply dval_mono; [apply dig_run_digits | lia].
Qed.

Lemma dig_run_flags_stop : forall fl s1 c r, Forall (fun c => is_flagc c = true) fl ->
  skipn (length (dig_run (fl ++ s1))) (fl ++ s1) = c :: r ->
  is_flagc c = true \/ skipn (length (dig_run s1)) s1 = c :: r.
Proof.
  induction fl as [|f fl IH]; intros s1 c r HF H; cbn [app dig_run] in H; [right; exact H|].
  inversion HF as [|? ? Hf HF']; subst.
  destruct (is_digit f) eqn:D; cbn [length skipn] in H.
  - exact (IH _ _ _ HF' H).
  - injection H as <- <-. left. exact Hf.
Qed.

Lemma flagc_not36 : forall c, is_flagc c = true -> c <> 36.
Proof. intros c H. destruct (flagc_cases _ H) as [E|[E|[E|[E|[E|E]]]]]; lia. Qed.
Lemma flagc_range : forall c, is_flagc c = true -> 32 <= c <= 48.
Proof. intros c H. destruct (flagc_cases _ H) as [E|[E|[E|[E|[E|E]]]]]; lia. Qed.

(** the literal run *)
Lemma lit_run_app : forall s, s = lit_run s ++ skipn (length (lit_run s)) s.
Proof.
  induction s as [|c s IH]; cbn [lit_run]; [reflexivity|].
  destruct ((c =? 0) || (c =? 37))%bool; cbn [length skipn app]; [reflexivity | f_equal; exact IH].
Qed.
Lemma lit_run_chars : forall s, Forall (fun c => c <> 0 /\ c <> 37) (lit_run s).
Proof.
  induction s as [|c s IH]; cbn [lit_run]; [constructor|].
  destruct ((c =? 0) || (c =? 37))%bool eqn:E; [constructor|].
  apply orb_false_iff in E. destruct E as [E1 E2]. apply Z.eqb_neq in E1, E2. constructor; [lia | exact IH].
Qed.
Lemma lit_run_nil : forall c s, lit_run (c :: s) = [] -> c = 0 \/ c = 37.
Proof.
  intros c s H. cbn [lit_run] in H. destruct ((c =? 0) || (c =? 37))%bool eqn:E; [|discriminate].
  apply orb_true_iff in E. destruct E as [E|E]; apply Z.eqb_eq in E; tauto.
Qed.

(** parse_dir leaves a suffix *)
Lemma skipn_tl : forall (l : list Z) k, tl (skipn k l) = skipn (S k) l.
Proof. induction l as [|x l IH]; intros [|k]; cbn; try reflexivity. apply IH. Qed.

Lemma parse_dir_skipn : forall s d s3, parse_dir s = Some (d, s3) -> exists k, s3 = skipn k s.
Proof.
  intros s d s3 H. pose proof (parse_dir_shape _ _ _ H) as SH. unfold dir_shape in SH. cbv zeta in SH.
  destruct SH as (_ & _ & _ & c2 & r2 & ES2 & ALT).
  destruct ALT as [(_ & _ & _ & _ & _ & n & _ & ->) | (_ & _ & _ & n & _ & ->)].
  - assert (Er2 : r2 = skipn (S (length (dig_run (skipn (length (flag_run s)) s)))) (skipn (length (flag_run s)) s))
      by (rewrite <- skipn_tl, ES2; reflexivity).
    rewrite Er2, !skipn_skipn. eexists. reflexivity.
  - rewrite !skipn_skipn. eexists. reflexivity.
Qed.
