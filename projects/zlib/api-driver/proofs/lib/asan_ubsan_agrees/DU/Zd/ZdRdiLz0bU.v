(*              (RDI r3, the LZ0s frame, part b,           ): what the fast / rle / huff strategies do to the lazy
   fields. [pz] = (match_available, match_length, prev_length, strategy, level): fill_window, insert_string,
   longest_match, the tallies and the flushes keep it (ZdPkKeepU, ZdLvKeepU). longest_match returns prev_length or a
   found length >= MIN_MATCH when lookahead >= MIN_MATCH ([lm_res]). A huff / rle body leaves match_length at 0 or as
   it was; a fast body at 0, as it was, or prev_length; none writes match_available, prev_length, the strategy or the
   level. Model level, image free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateInvKeep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require LmatchModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdLvKeepU ZdPkKeepU ZdCpPrimU.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac ifs := repeat (cbv beta match; match goal with |- context [if ?b then _ else _] =>
  lazymatch b with true => fail | false => fail | _ => destruct b end end).
Local Ltac setters := cbn [fst snd ds_strstart ds_block_start ds_lookahead ds_strm ds_match_length ds_prev_length
  ds_match_available ds_strategy ds_level set_lookahead set_strstart set_block_start set_match_length set_match_start
  set_ins_h set_match_available set_prev_length set_prev_match set_insert set_sym_next set_matches set_window
  set_high_water set_head set_prev] in *.

(** * The five lazy-match fields the strategies other than slow never write but match_length *)
Definition pz (s : deflate_state) : Z * Z * Z * Z * Z :=
  (ds_match_available s, ds_match_length s, ds_prev_length s, ds_strategy s, ds_level s).
Definition pm (s : deflate_state) : Z * Z * Z * Z :=
  (ds_match_available s, ds_prev_length s, ds_strategy s, ds_level s).

Lemma pz_of : forall a b, ZdPkKeepU.pkk a = ZdPkKeepU.pkk b -> ZdLvKeepU.lvk a = ZdLvKeepU.lvk b -> pz a = pz b.
Proof.
  intros a b P L. unfold ZdPkKeepU.pkk, ZdLvKeepU.lvk, pz in *.
  injection P as _ _ _ _ _ _ _ _ P1 P2 P3 P4. injection L as _ _ _ _ _ _ _ _ L1. rewrite P1, P2, P3, P4, L1. reflexivity.
Qed.

Lemma pz_fill_window : forall s, pz (fill_window s) = pz s.
Proof. intros s. exact (pz_of _ _ (ZdPkKeepU.pkk_fill_window s) (ZdLvKeepU.lvk_fill_window s)). Qed.
Lemma pz_insert_string : forall s c, pz (fst (insert_string s c)) = pz s.
Proof. intros s c. exact (pz_of _ _ (ZdPkKeepU.pkk_insert_string s c) (ZdLvKeepU.lvk_insert_string s c)). Qed.
Lemma pz_longest_match : forall s c, pz (fst (longest_match s c)) = pz s.
Proof. intros s c. exact (pz_of _ _ (ZdPkKeepU.pkk_longest_match s c) (ZdLvKeepU.lvk_longest_match s c)). Qed.
Lemma pz_flush_block : forall s l, pz (fst (flush_block s l)) = pz s.
Proof. intros s l. exact (pz_of _ _ (ZdPkKeepU.pkk_flush_block s l) (ZdLvKeepU.lvk_flush_block s l)). Qed.
Lemma pz_flush_block_only : forall s l, pz (flush_block_only s l) = pz s.
Proof. intros s l. exact (pz_of _ _ (ZdPkKeepU.pkk_flush_block_only s l) (ZdLvKeepU.lvk_flush_block_only s l)). Qed.
Lemma pz_tally_lit : forall s c, pz (fst (tr_tally_lit s c)) = pz s.
Proof. intros s c. exact (pz_of _ _ (ZdPkKeepU.pkk_tr_tally_lit s c) (ZdLvKeepU.lvk_tr_tally_lit s c)). Qed.
Lemma pz_tally_dist : forall s d l, pz (fst (tr_tally_dist s d l)) = pz s.
Proof. intros s d l. exact (pz_of _ _ (ZdPkKeepU.pkk_tr_tally_dist s d l) (ZdLvKeepU.lvk_tr_tally_dist s d l)). Qed.
Lemma pz_deflate_tail : forall s f, pz (fst (deflate_tail s f)) = pz s.
Proof. intros s f. exact (pz_of _ _ (ZdPkKeepU.pkk_deflate_tail s f) (ZdLvKeepU.lvk_deflate_tail s f)). Qed.
Lemma pz_deflate_stored : forall s f, pz (fst (deflate_stored s f)) = pz s.
Proof. intros s f. exact (pz_of _ _ (ZdPkKeepU.pkk_deflate_stored s f) (ZdLvKeepU.lvk_deflate_stored s f)). Qed.

(** * longest_match's result: prev_length, or a found length >= MIN_MATCH (capped by a lookahead >= MIN_MATCH) *)
Lemma lm_cmpk_ge : forall k w sc mt, (0 < k)%nat -> sc + 1 <= fst (fst (lm_cmpk k w sc mt)).
Proof.
  intros [|k] w sc mt H; [lia |]. cbn [lm_cmpk].
  destruct (arr_get w (sc + 1) =? arr_get w (mt + 1)).
  - destruct (lm_cmpk k w (sc + 1) (mt + 1)) as [[a b] c] eqn:E. cbn [fst].
    destruct (LmatchModel.lm_cmpk_bound _ _ _ _ _ _ _ E) as (B & _). lia.
  - cbn [fst]. lia.
Qed.

Lemma lm_cmp_loop_mono : forall n w sc mt se, sc <= lm_cmp_loop n w sc mt se.
Proof.
  induction n as [|n IH]; intros w sc mt se; cbn [lm_cmp_loop]; [lia |].
  destruct (lm_cmpk 8 w sc mt) as [[a b] c] eqn:E.
  destruct (LmatchModel.lm_cmpk_bound _ _ _ _ _ _ _ E) as (B & _).
  destruct (c && (a <? se)); [specialize (IH w a b se); lia | lia].
Qed.

Lemma lm_cmp_loop_ge1 : forall n w sc mt se, (0 < n)%nat -> sc + 1 <= lm_cmp_loop n w sc mt se.
Proof.
  intros [|n] w sc mt se H; [lia |]. cbn [lm_cmp_loop].
  pose proof (lm_cmpk_ge 8 w sc mt ltac:(lia)) as G.
  destruct (lm_cmpk 8 w sc mt) as [[a b] c] eqn:E. cbn [fst] in G.
  destruct (c && (a <? se)); [pose proof (lm_cmp_loop_mono n w a b se); lia | lia].
Qed.

Lemma lm_body_bl : forall s cm ch bl nm lim se1 se s' b' e1 e2 c' l' k',
  longest_match_body s cm ch bl nm lim se1 se = (s', b', e1, e2, c', l', k') -> b' = bl \/ MIN_MATCH <= b'.
Proof.
  intros s cm ch bl nm lim se1 se s' b' e1 e2 c' l' k' H. revert H. unfold longest_match_body. cbv zeta.
  pose proof (lm_cmp_loop_ge1 33 (ds_window s) (ds_strstart s + 2) (cm + 2) (ds_strstart s + MAX_MATCH)
                ltac:(lia)) as G.
  remember (lm_cmp_loop 33 (ds_window s) (ds_strstart s + 2) (cm + 2) (ds_strstart s + MAX_MATCH)) as LL eqn:EL.
  clear EL.
  ifs; intros H; injection H as _ <- _ _ _ _ _; unfold MIN_MATCH, MAX_MATCH in *; lia.
Qed.

Lemma lm_loop_bl : forall fuel s cm ch bl nm lim se1 se,
  snd (longest_match_loop fuel s cm ch bl nm lim se1 se) = bl
  \/ MIN_MATCH <= snd (longest_match_loop fuel s cm ch bl nm lim se1 se).
Proof.
  induction fuel as [|f IH]; intros s cm ch bl nm lim se1 se; [left; reflexivity |].
  cbn [longest_match_loop].
  destruct (longest_match_body s cm ch bl nm lim se1 se) as [[[[[[s1 b1] e1] e2] c1] l1] k] eqn:E.
  pose proof (lm_body_bl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E) as B.
  destruct k; [| cbn [snd]; exact B].
  destruct (IH s1 c1 l1 b1 nm lim e1 e2) as [R|R]; [rewrite R; exact B | right; exact R].
Qed.

Lemma lm_res : forall s c, MIN_MATCH <= ds_lookahead s ->
  snd (longest_match s c) = ds_prev_length s \/ MIN_MATCH <= snd (longest_match s c).
Proof.
  intros s c L. unfold longest_match. cbv zeta. rewrite lm_trips_fuel.
  match goal with |- context [longest_match_loop ?fu s c ?ch (ds_prev_length s) ?nm ?lim ?a ?b] =>
    pose proof (lm_loop_bl fu s c ch (ds_prev_length s) nm lim a b) as R;
    destruct (ZdCpPrimU.lm_loop_shape fu s c ch (ds_prev_length s) nm lim a b) as (v & bl & EQ);
    rewrite EQ in R |- *
  end.
  cbn [snd] in R. rewrite LmatchModel.sms_lookahead.
  destruct (bl <=? ds_lookahead s); cbn [snd]; [exact R | right; exact L].
Qed.

(** rle's run compare: the same shape *)
Lemma rle_cmpk_bound : forall k w p sc sc' ok, rle_cmpk k w p sc = (sc', ok) ->
  sc <= sc' <= sc + Z.of_nat k /\ (ok = true -> sc' = sc + Z.of_nat k).
Proof.
  induction k as [|k IH]; intros w p sc sc' ok H; cbn [rle_cmpk] in H.
  - injection H as <- <-. split; [lia | intros _; lia].
  - destruct (p =? arr_get w (sc + 1)).
    + apply IH in H. destruct H as (H1 & H2). split; [lia | intros E; specialize (H2 E); lia].
    + injection H as <- <-. split; [lia | intros E; discriminate E].
Qed.

Lemma rle_cmp_loop_mono : forall n w p sc se, sc <= rle_cmp_loop n w p sc se.
Proof.
  induction n as [|n IH]; intros w p sc se; cbn [rle_cmp_loop]; [lia |].
  destruct (rle_cmpk 8 w p sc) as [a c] eqn:E.
  destruct (rle_cmpk_bound _ _ _ _ _ _ E) as (B & _).
  destruct (c && (a <? se)); [specialize (IH w p a se); lia | lia].
Qed.

Lemma rle_cmpk_ge : forall k w p sc, (0 < k)%nat -> sc + 1 <= fst (rle_cmpk k w p sc).
Proof.
  intros [|k] w p sc H; [lia |]. cbn [rle_cmpk].
  destruct (p =? arr_get w (sc + 1)).
  - destruct (rle_cmpk k w p (sc + 1)) as [a c] eqn:E. cbn [fst].
    destruct (rle_cmpk_bound _ _ _ _ _ _ E) as (B & _). lia.
  - cbn [fst]. lia.
Qed.

Lemma rle_cmp_loop_ge1 : forall n w p sc se, (0 < n)%nat -> sc + 1 <= rle_cmp_loop n w p sc se.
Proof.
  intros [|n] w p sc se H; [lia |]. cbn [rle_cmp_loop].
  pose proof (rle_cmpk_ge 8 w p sc ltac:(lia)) as G.
  destruct (rle_cmpk 8 w p sc) as [a c] eqn:E. cbn [fst] in G.
  destruct (c && (a <? se)); [pose proof (rle_cmp_loop_mono n w p a se); lia | lia].
Qed.

(** * The bodies *)
Definition JB (s r : deflate_state) : Prop :=
  pm r = pm s /\ (ds_match_length r = 0 \/ ds_match_length r = ds_match_length s).
Definition JF (s r : deflate_state) : Prop :=
  pm r = pm s /\ (ds_match_length r = 0 \/ ds_match_length r = ds_match_length s
                  \/ ds_match_length r = ds_prev_length s).
Definition JBp {A : Type} (s : deflate_state) (r : deflate_state * A) : Prop := JB s (fst r).
Definition JFp {A : Type} (s : deflate_state) (r : deflate_state * A) : Prop := JF s (fst r).

Local Ltac pzinj := unfold pz, pm in *;
  repeat match goal with H : (_, _) = (_, _) |- _ => injection H; clear H; intros end.
Local Ltac jfin := unfold JBp, JFp, JB, JF in *; cbn [fst] in *; pzinj; setters;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat match goal with H : (_, _) = (_, _) |- _ => injection H; clear H; intros end;
  first [ split; [unfold pm; congruence | first [left; congruence | right; congruence | right; left; congruence
                                                | right; right; congruence | lia]] | idtac ].

Lemma huff_body_J : forall s f, JBp s (deflate_huff_body s f).
Proof.
  intros s f. unfold deflate_huff_body.
  lazymatch goal with |- JBp s (match ?e with pair _ _ => _ end) =>
    assert (FA : pz (fst e) = pz s)
      by (destruct (_ =? 0); cbv zeta; [pose proof (pz_fill_window s); ifs; cbn [fst]; assumption | reflexivity]);
    revert FA; destruct e as [s0 early]; cbv beta match; intros FA
  end.
  destruct early as [o|]; cbv beta match; [cbn [fst]; jfin |].
  cbv zeta.
  match goal with |- context [tr_tally_lit ?x ?c] =>
    pose proof (pz_tally_lit x c) as T; destruct (tr_tally_lit x c) as [t1 bf] end. cbn [fst] in T.
  destruct bf; cbv beta match.
  - match goal with |- context [flush_block ?x 0] => pose proof (pz_flush_block x 0) as F; destruct (flush_block x 0) as [t2 r] end.
    cbn [fst] in F. destruct r; cbn [fst]; jfin.
  - cbn [fst]. jfin.
Qed.

Lemma rle_body_J : forall s f, JBp s (deflate_rle_body s f).
Proof.
  intros s f. unfold deflate_rle_body.
  lazymatch goal with |- JBp s (match ?e with pair _ _ => _ end) =>
    assert (FA : pz (fst e) = pz s)
      by (destruct (_ <=? _); cbv zeta; [pose proof (pz_fill_window s); ifs; cbn [fst]; assumption | reflexivity]);
    revert FA; destruct e as [s0 early]; cbv beta match; intros FA
  end.
  destruct early as [o|]; cbv beta match; [cbn [fst]; jfin |].
  cbv zeta.
  (* the run: match_length 0, or a run of >= MIN_MATCH capped by a lookahead >= MIN_MATCH *)
  lazymatch goal with |- context [if (MIN_MATCH <=? ds_lookahead ?x) && (0 <? ds_strstart ?x) then ?a else ?x] =>
    assert (FR : pm (if (MIN_MATCH <=? ds_lookahead x) && (0 <? ds_strstart x) then a else x) = pm s0
                 /\ (ds_match_length (if (MIN_MATCH <=? ds_lookahead x) && (0 <? ds_strstart x) then a else x) = 0
                     \/ MIN_MATCH <= ds_match_length (if (MIN_MATCH <=? ds_lookahead x) && (0 <? ds_strstart x) then a else x))
                 /\ ds_lookahead (if (MIN_MATCH <=? ds_lookahead x) && (0 <? ds_strstart x) then a else x)
                    = ds_lookahead s0);
    [ destruct ((MIN_MATCH <=? ds_lookahead x) && (0 <? ds_strstart x)) eqn:C; cbv beta match;
      [ apply andb_true_iff in C as (C1 & C2); apply Z.leb_le in C1;
        match goal with |- context [rle_cmpk 3 ?w ?p ?sc] => destruct (rle_cmpk 3 w p sc) as [sc1 ok] eqn:RK end;
        cbv beta match; destruct ok; cbv beta match zeta;
        [ destruct (rle_cmpk_bound _ _ _ _ _ _ RK) as (_ & RS); specialize (RS eq_refl);
          match goal with |- context [rle_cmp_loop 33 ?w ?p ?q ?se] =>
            pose proof (rle_cmp_loop_ge1 33 w p q se ltac:(lia)) as RL;
            generalize dependent (rle_cmp_loop 33 w p q se); intros sc2 RL
          end;
          ifs; unfold pm in *; setters; unfold MIN_MATCH, MAX_MATCH in *; pzinj; (split; [congruence | split; lia])
        | unfold pm in *; setters; split; [pzinj; congruence | split; [left; reflexivity | reflexivity]] ]
      | unfold pm in *; setters; split; [pzinj; congruence | split; [left; reflexivity | reflexivity]] ]
    | remember (if (MIN_MATCH <=? ds_lookahead x) && (0 <? ds_strstart x) then a else x) as s1 eqn:E1; clear E1 ]
  end.
  destruct FR as (FR1 & FR2 & FR3).
  lazymatch goal with |- JBp s (match ?e with pair _ _ => _ end) =>
    assert (FD : pm (fst e) = pm s1 /\ ds_match_length (fst e) = 0);
    [ destruct (MIN_MATCH <=? ds_match_length s1) eqn:M; cbv beta match;
      [ match goal with |- context [tr_tally_dist s1 ?a ?b] =>
          pose proof (pz_tally_dist s1 a b) as T; destruct (tr_tally_dist s1 a b) as [t1 bf] end;
        cbv beta match zeta; cbn [fst] in T; pzinj; setters; split; [unfold pm; congruence | reflexivity]
      | apply Z.leb_gt in M;
        match goal with |- context [tr_tally_lit s1 ?a] =>
          pose proof (pz_tally_lit s1 a) as T; destruct (tr_tally_lit s1 a) as [t1 bf] end;
        cbv beta match zeta; cbn [fst] in T; pzinj; setters; split; [unfold pm; congruence |];
        destruct FR2 as [Z0|Z0]; [congruence | lia] ]
    | revert FD; destruct e as [s4 bflush]; cbv beta match; intros (FD1 & FD2) ]
  end.
  destruct bflush; cbv beta match.
  - match goal with |- context [flush_block ?x 0] => pose proof (pz_flush_block x 0) as F; destruct (flush_block x 0) as [t2 r] end.
    cbn [fst] in F. destruct r; cbn [fst]; unfold JBp, JB; cbn [fst] in *; pzinj; (split; [unfold pm in *; congruence | left; congruence]).
  - unfold JBp, JB. cbn [fst] in *. pzinj. split; [congruence | left; exact FD2].
Qed.

(** deflate_fast_insert with fuel = match_length: match_length ends at 0, pm kept *)
Lemma fast_insert_pm : forall n x, Z.of_nat n = ds_match_length x ->
  pm (deflate_fast_insert n x) = pm x /\ ds_match_length (deflate_fast_insert n x) = 0.
Proof.
  induction n as [|n IH]; intros x E.
  - cbn. split; [reflexivity | lia].
  - cbn [deflate_fast_insert]. cbv zeta.
    match goal with |- context [insert_string ?y ?c] =>
      pose proof (pz_insert_string y c) as P; destruct (insert_string y c) as [x2 h] end.
    cbn [fst] in P. cbv beta match.
    remember (set_match_length x2 (ds_match_length x2 - 1)) as x3 eqn:E3.
    assert (F3 : pm x3 = pm x /\ ds_match_length x3 = ds_match_length x - 1)
      by (subst x3; unfold pz, pm in *; pzinj; setters; split; [congruence | lia]).
    clear E3 P. destruct F3 as (F3 & F3m).
    destruct (negb _) eqn:Z0.
    + destruct (IH x3 ltac:(lia)) as (R1 & R2). split; [congruence | exact R2].
    + apply negb_false_iff, Z.eqb_eq in Z0. split; [exact F3 | exact Z0].
Qed.

Lemma fast_body_J : forall s f, JFp s (deflate_fast_body s f).
Proof.
  intros s f. unfold deflate_fast_body.
  lazymatch goal with |- JFp s (match ?e with pair _ _ => _ end) =>
    assert (FA : pz (fst e) = pz s)
      by (destruct (_ <? _); cbv zeta; [pose proof (pz_fill_window s); ifs; cbn [fst]; assumption | reflexivity]);
    revert FA; destruct e as [s0 early]; cbv beta match; intros FA
  end.
  destruct early as [o|]; cbv beta match; [jfin |].
  lazymatch goal with |- JFp s (match ?e with pair _ _ => _ end) =>
    assert (FB : pz (fst e) = pz s0 /\ (snd e <> NIL -> MIN_MATCH <= ds_lookahead (fst e)));
    [ destruct (MIN_MATCH <=? ds_lookahead s0) eqn:LA; cbv beta match;
      [ apply Z.leb_le in LA; split; [apply pz_insert_string |];
        intros _; destruct (ZdCpPrimU.PFE_insert_string s0 (ds_strstart s0)) as (_ & _ & PL & _);
        rewrite PL; exact LA
      | split; [reflexivity | intros H; exfalso; apply H; reflexivity] ]
    | revert FB; destruct e as [s2 hh]; cbv beta match; intros (FB & FBl) ]
  end.
  cbv zeta.
  (* the match search: match_length as it was, prev_length, or a found length >= MIN_MATCH *)
  lazymatch goal with |- context [if negb (hh =? NIL) && ?c then ?a else s2] =>
    assert (FC : pm (if negb (hh =? NIL) && c then a else s2) = pm s2
                 /\ (ds_match_length (if negb (hh =? NIL) && c then a else s2) = ds_match_length s2
                     \/ ds_match_length (if negb (hh =? NIL) && c then a else s2) = ds_prev_length s2
                     \/ MIN_MATCH <= ds_match_length (if negb (hh =? NIL) && c then a else s2)));
    [ destruct (negb (hh =? NIL) && c) eqn:C; cbv beta match;
      [ apply andb_true_iff in C as (C1 & _); apply negb_true_iff, Z.eqb_neq in C1;
        specialize (FBl C1);
        pose proof (pz_longest_match s2 hh) as L; pose proof (lm_res s2 hh FBl) as R;
        destruct (longest_match s2 hh) as [x ml]; cbn [fst snd] in L, R; cbv beta match;
        unfold pz, pm in *; pzinj; setters;
        split; [congruence | destruct R as [R|R]; [right; left; congruence | right; right; exact R]]
      | split; [reflexivity | left; reflexivity] ]
    | remember (if negb (hh =? NIL) && c then a else s2) as s3 eqn:E3; clear E3 ]
  end.
  destruct FC as (FC & FCm).
  lazymatch goal with |- JFp s (match ?e with pair _ _ => _ end) =>
    assert (FD : pm (fst e) = pm s3
                 /\ (ds_match_length (fst e) = 0 \/ (ds_match_length (fst e) = ds_match_length s3
                                                     /\ ds_match_length s3 < MIN_MATCH)));
    [ destruct (MIN_MATCH <=? ds_match_length s3) eqn:M; cbv beta match;
      [ apply Z.leb_le in M; unfold MIN_MATCH in M;
        match goal with |- context [tr_tally_dist s3 ?a ?b] =>
          pose proof (pz_tally_dist s3 a b) as T; destruct (tr_tally_dist s3 a b) as [t1 bf] end;
        cbn [fst] in T; cbv beta match zeta;
        destruct (_ && _); cbv beta match zeta;
        [ match goal with |- context [deflate_fast_insert ?n ?y] =>
            destruct (fast_insert_pm n y ltac:(unfold pz in T; pzinj; setters; rewrite Z2Nat.id by lia; lia))
              as (I1 & I2);
            revert I1 I2; generalize (deflate_fast_insert n y); intros t4 I1 I2
          end;
          unfold pz, pm in *; pzinj; setters; split; [congruence | left; exact I2]
        | unfold pz, pm in *; pzinj; setters; split; [congruence | left; reflexivity] ]
      | apply Z.leb_gt in M;
        match goal with |- context [tr_tally_lit s3 ?a] =>
          pose proof (pz_tally_lit s3 a) as T; destruct (tr_tally_lit s3 a) as [t1 bf] end;
        cbn [fst] in T; cbv beta match zeta; unfold pz, pm in *; pzinj; setters;
        split; [congruence | right; split; [congruence | exact M]] ]
    | revert FD; destruct e as [s4 bflush]; cbv beta match; intros (FD1 & FD2) ]
  end.
  assert (FE : JF s s4).
  { cbn [fst snd] in *. unfold JF, pz, pm in *. pzinj. split; [congruence |].
    destruct FD2 as [Z0 | (E4 & L4)]; [left; exact Z0 |].
    destruct FCm as [E|[E|E]]; [right; left; congruence | right; right; congruence | lia]. }
  destruct bflush; cbv beta match.
  - match goal with |- context [flush_block ?x 0] => pose proof (pz_flush_block x 0) as F; destruct (flush_block x 0) as [t2 r] end.
    cbn [fst] in F. destruct r; unfold JFp, JF in *; cbn [fst] in *; unfold pz, pm in *; pzinj;
      (split; [congruence | destruct FE as (_ & [E|[E|E]]); [left | right; left | right; right]; congruence]).
  - unfold JFp. cbn [fst]. exact FE.
Qed.
