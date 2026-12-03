(*              (RDI r3, the LZ0s frame, part d,           ): the slow strategy keeps [SI]: match_length and
   prev_length never 1, a prev_length of a match below the match_length that superseded it (the lazy step), a pending
   match past block_start, block_start <= strstart, the strategy and the level. Each iteration resets match_length to
   MIN_MATCH - 1 and copies it into prev_length first; longest_match gives prev_length or a length >= MIN_MATCH
   (ZdRdiLz0bU.lm_res); the match step drains prev_length to 0 and clears the pending match; the two literal steps
   move strstart past block_start. A slow result other than need_more has no pending match. Model level, image
   free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateInvKeep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require LmatchModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdRdiLz0bU ZdRdiLz0cU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdCpPrimU ZdCpSlowU.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac ifs := repeat (cbv beta match; match goal with |- context [if ?b then _ else _] =>
  lazymatch b with true => fail | false => fail | _ => destruct b end end).
Local Ltac setters := cbn [fst snd ds_strstart ds_block_start ds_lookahead ds_strm ds_match_length ds_prev_length
  ds_match_available ds_strategy ds_level set_lookahead set_strstart set_block_start set_match_length set_match_start
  set_ins_h set_match_available set_prev_length set_prev_match set_insert set_sym_next set_matches set_window
  set_high_water set_head set_prev] in *.
Local Ltac pzinj := unfold pz, pm in *;
  repeat match goal with H : (_, _) = (_, _) |- _ => injection H; clear H; intros end.

Definition SI (ST LV : Z) (s : deflate_state) : Prop :=
  (ds_match_length s = 0 \/ 2 <= ds_match_length s)
  /\ (ds_prev_length s = 0 \/ 2 <= ds_prev_length s)
  /\ (MIN_MATCH <= ds_prev_length s -> ds_prev_length s < ds_match_length s)
  /\ (ds_match_available s <> 0 -> ds_block_start s < ds_strstart s)
  /\ ds_block_start s <= ds_strstart s
  /\ ds_strategy s = ST /\ ds_level s = LV.
Definition SIp {A : Type} (ST LV : Z) (r : deflate_state * A) : Prop := SI ST LV (fst r).

(** the fields SI reads, kept: SI carries over *)
Lemma SI_keep : forall ST LV x y, SI ST LV x ->
  ds_match_length y = ds_match_length x -> ds_prev_length y = ds_prev_length x ->
  ds_match_available y = ds_match_available x -> ds_strategy y = ds_strategy x -> ds_level y = ds_level x ->
  ds_strstart y - ds_block_start y = ds_strstart x - ds_block_start x -> SI ST LV y.
Proof.
  intros ST LV x y (A1 & A2 & A3 & A4 & A5 & A6 & A7) E1 E2 E3 E4 E5 E6. unfold SI.
  rewrite E1, E2, E3, E4, E5.
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [intros H; specialize (A4 H); lia|].
  split; [lia|]. split; [exact A6| exact A7].
Qed.

Lemma SI_pz_pfe : forall ST LV x y, SI ST LV x -> pz y = pz x -> ZdCpPrimU.PFE x y -> SI ST LV y.
Proof.
  intros ST LV x y S P (P1 & P2 & _ & _). pzinj. apply (SI_keep ST LV x y S); congruence.
Qed.

(** a flush with no pending match: block_start := strstart, pz kept *)
Lemma SI_flush : forall ST LV x y, SI ST LV x -> ds_match_available x = 0 -> pz y = pz x ->
  ds_strstart y = ds_strstart x -> ds_block_start y = ds_strstart x -> SI ST LV y.
Proof.
  intros ST LV x y (A1 & A2 & A3 & A4 & A5 & A6 & A7) M0 P E1 E2. unfold pz in P.
  injection P as P1 P2 P3 P4 P5. unfold SI.
  rewrite P1, P2, P3, P4, P5.
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [intros H; exfalso; exact (H M0)|]. split; [lia|]. split; [exact A6| exact A7].
Qed.

(** deflate_slow_insert with fuel = prev_length: prev_length ends at 0; strstart moves by prev_length; the rest of pz
    and block_start kept *)
Lemma slow_insert_pz : forall n x mi, Z.of_nat n = ds_prev_length x ->
  ds_prev_length (deflate_slow_insert n x mi) = 0
  /\ ds_match_length (deflate_slow_insert n x mi) = ds_match_length x
  /\ ds_match_available (deflate_slow_insert n x mi) = ds_match_available x
  /\ ds_strategy (deflate_slow_insert n x mi) = ds_strategy x
  /\ ds_level (deflate_slow_insert n x mi) = ds_level x.
Proof.
  induction n as [|n IH]; intros x mi E.
  - cbn. repeat split; lia.
  - cbn [deflate_slow_insert]. cbv zeta.
    remember (set_strstart x (ds_strstart x + 1)) as x1 eqn:E1.
    assert (F2 : pz (if ds_strstart x1 <=? mi then fst (insert_string x1 (ds_strstart x1)) else x1) = pz x1)
      by (destruct (_ <=? _); [apply pz_insert_string | reflexivity]).
    remember (if ds_strstart x1 <=? mi then fst (insert_string x1 (ds_strstart x1)) else x1) as x2 eqn:E2. clear E2.
    remember (set_prev_length x2 (ds_prev_length x2 - 1)) as x3 eqn:E3.
    assert (F3 : ds_prev_length x3 = ds_prev_length x - 1 /\ ds_match_length x3 = ds_match_length x
                 /\ ds_match_available x3 = ds_match_available x /\ ds_strategy x3 = ds_strategy x
                 /\ ds_level x3 = ds_level x)
      by (subst x3 x1; pzinj; setters; repeat split; lia).
    clear E3 E1 F2. destruct F3 as (Q1 & Q2 & Q3 & Q4 & Q5).
    destruct (negb _) eqn:Z0.
    + destruct (IH x3 mi ltac:(lia)) as (R1 & R2 & R3 & R4 & R5). repeat split; congruence.
    + apply negb_false_iff, Z.eqb_eq in Z0. repeat split; congruence.
Qed.

Lemma slow_body_SI : forall ST LV s f, SI ST LV s -> SIp ST LV (deflate_slow_body s f).
Proof.
  intros ST LV s f S0. unfold deflate_slow_body.
  lazymatch goal with |- SIp ST LV (match ?e with pair _ _ => _ end) =>
    assert (FA : SI ST LV (fst e));
    [ destruct (ds_lookahead s <? MIN_LOOKAHEAD); cbv zeta;
      [ pose proof (pz_fill_window s) as P; pose proof (ZdCpPrimU.FWK_fill_window s) as (W & _);
        (* (C)                    span is unfolded on a VARIABLE once (SPN) and W is used by a real rewrite. The laid
           `unfold .. in W; exact W` left the kernel to convert `span (fill_window s)` with a subtraction itself. *)
        assert (SPN : forall x : deflate_state, ZdCpPrimU.span x = ds_strstart x - ds_block_start x)
          by (intros x; reflexivity);
        assert (SW : SI ST LV (fill_window s))
          by (apply (SI_keep ST LV s); [exact S0 | pzinj; congruence | pzinj; congruence | pzinj; congruence
                                         | pzinj; congruence | pzinj; congruence
                                         | rewrite <- (SPN (fill_window s)), <- (SPN s); exact W]);
        ifs; cbn [fst]; exact SW
      | exact S0 ]
    | revert FA; destruct e as [s0 early]; cbv beta match; intros FA ]
  end.
  cbn [fst] in FA.
  destruct early as [o|]; cbv beta match; [unfold SIp; cbn [fst]; exact FA |].
  lazymatch goal with |- SIp ST LV (match ?e with pair _ _ => _ end) =>
    assert (FB : SI ST LV (fst e) /\ ds_lookahead (fst e) = ds_lookahead s0
                 /\ (snd e <> NIL -> MIN_MATCH <= ds_lookahead (fst e)));
    [ destruct (MIN_MATCH <=? ds_lookahead s0) eqn:LA; cbv beta match;
      [ apply Z.leb_le in LA;
        pose proof (ZdCpPrimU.PFE_insert_string s0 (ds_strstart s0)) as PF;
        split; [exact (SI_pz_pfe ST LV s0 _ FA (pz_insert_string s0 (ds_strstart s0)) PF) |];
        destruct PF as (_ & _ & PL & _); split; [exact PL | intros _; rewrite PL; exact LA]
      | cbn [fst snd]; split; [exact FA |]; split; [reflexivity | intros H; exfalso; apply H; reflexivity] ]
    | revert FB; destruct e as [s2 hh]; cbv beta match; intros FB ]
  end.
  cbn [fst snd] in FB. destruct FB as (FB & FBla & FBl).
  cbv zeta.
  lazymatch goal with |- context [set_match_length (set_prev_match (set_prev_length s2 (ds_match_length s2)) ?a) ?b] =>
    remember (set_match_length (set_prev_match (set_prev_length s2 (ds_match_length s2)) a) b) as s3 eqn:E3
  end.
  assert (F3 : ds_prev_length s3 = ds_match_length s2 /\ ds_match_length s3 = MIN_MATCH - 1
               /\ ds_match_available s3 = ds_match_available s2 /\ ds_strategy s3 = ds_strategy s2
               /\ ds_level s3 = ds_level s2 /\ ds_strstart s3 = ds_strstart s2
               /\ ds_block_start s3 = ds_block_start s2 /\ ds_lookahead s3 = ds_lookahead s2)
    by (subst s3; setters; repeat split).
  clear E3.
  (* the lazy search: match_length MIN_MATCH - 1, prev_length, or a found length >= MIN_MATCH; the rest kept *)
  lazymatch goal with |- context [if ?c then ?a else s3] =>
    assert (F4 : (ds_match_length (if c then a else s3) = MIN_MATCH - 1
                  \/ ds_match_length (if c then a else s3) = ds_prev_length s3
                  \/ MIN_MATCH <= ds_match_length (if c then a else s3))
                 /\ ds_prev_length (if c then a else s3) = ds_prev_length s3
                 /\ ds_match_available (if c then a else s3) = ds_match_available s3
                 /\ ds_strategy (if c then a else s3) = ds_strategy s3
                 /\ ds_level (if c then a else s3) = ds_level s3
                 /\ ds_strstart (if c then a else s3) = ds_strstart s3
                 /\ ds_block_start (if c then a else s3) = ds_block_start s3
                 /\ ds_lookahead (if c then a else s3) = ds_lookahead s3);
    [ destruct c eqn:C; cbv beta match;
      [ apply andb_true_iff in C as (C & _); apply andb_true_iff in C as (C1 & _);
        apply negb_true_iff, Z.eqb_neq in C1;
        assert (LA3 : MIN_MATCH <= ds_lookahead s3) by (destruct F3 as (_ & _ & _ & _ & _ & _ & _ & F38); rewrite F38;
                                                         exact (FBl C1));
        destruct (ZdCpPrimU.lm_shape s3 hh) as (v & EV);
        pose proof (lm_res s3 hh LA3) as R;
        destruct (longest_match s3 hh) as [x ml]; cbn [fst snd] in EV, R; subst x; cbv beta match zeta;
        ifs; setters; repeat split; try reflexivity;
        first [ left; reflexivity | destruct R as [R|R]; [right; left; exact R | right; right; exact R] ]
      | repeat split; [left; destruct F3 as (_ & F32 & _); exact F32] ]
    | remember (if c then a else s3) as s4 eqn:E4; clear E4 ]
  end.
  destruct F3 as (F31 & F32 & F33 & F34 & F35 & F36 & F37 & F38).
  destruct F4 as (F41 & F42 & F43 & F44 & F45 & F46 & F47 & F48).
  destruct FB as (B1 & B2 & B3 & B4 & B5 & B6 & B7).
  (* the facts about s4 every branch reads *)
  assert (ML4 : ds_match_length s4 = 0 \/ 2 <= ds_match_length s4)
    by (unfold MIN_MATCH in *; destruct F41 as [E|[E|E]]; [right; lia | rewrite E, F31; exact B1 | right; lia]).
  assert (PL4 : ds_prev_length s4 = 0 \/ 2 <= ds_prev_length s4) by (rewrite F42, F31; exact B1).
  assert (BS4 : ds_block_start s4 <= ds_strstart s4) by lia.
  destruct ((MIN_MATCH <=? ds_prev_length s4) && (ds_match_length s4 <=? ds_prev_length s4)) eqn:MB.
  - (* the match step *)
    apply andb_true_iff in MB as (MB1 & MB2). apply Z.leb_le in MB1, MB2. unfold MIN_MATCH in MB1.
    cbv zeta.
    match goal with |- context [tr_tally_dist s4 ?a ?b] =>
      pose proof (pz_tally_dist s4 a b) as T; pose proof (ZdCpPrimU.PFE_tally_dist s4 a b) as TP;
      destruct (tr_tally_dist s4 a b) as [t1 bf] end.
    cbn [fst] in T, TP. cbv beta match zeta.
    match goal with |- context [deflate_slow_insert ?n ?y ?mi] =>
      assert (NY : Z.of_nat n = ds_prev_length y) by (rewrite Z2Nat.id; [reflexivity | pzinj; setters; lia]);
      destruct (slow_insert_pz n y mi NY) as (I1 & I2 & I3 & I4 & I5);
      destruct (ZdCpSlowU.slow_insert_facts n y mi NY) as (J1 & J2 & _ & _);
      revert I1 I2 I3 I4 I5 J1 J2; generalize (deflate_slow_insert n y mi); intros t3 I1 I2 I3 I4 I5 J1 J2
    end.
    unfold ZdCpPrimU.PFE in TP. destruct TP as (TP1 & TP2 & _ & _). pzinj. setters.
    match goal with |- context [flush_block ?x 0] => remember x as t4 eqn:E4 end.
    assert (S4 : SI ST LV t4 /\ ds_match_available t4 = 0).
    { subst t4. unfold SI. setters. unfold MIN_MATCH in *.
      split; [| reflexivity].
      split; [right; lia |]. split; [left; exact I1 |]. split; [intros HX; lia |].
      split; [intros HY; exfalso; apply HY; reflexivity |].
      split; [lia |]. split; congruence. }
    clear E4. destruct S4 as (S4 & MA4).
    destruct bf; cbv beta match.
    + pose proof (pz_flush_block t4 0) as F. pose proof (ZdCpPrimU.FLK_fb t4 0) as FL.
      destruct (flush_block t4 0) as [t5 r]. cbn [fst] in F, FL. unfold ZdCpPrimU.FLK in FL.
      destruct FL as (FL1 & FL2 & _ & _).
      pose proof (SI_flush ST LV t4 t5 S4 MA4 F FL1 FL2) as S5.
      destruct r; unfold SIp; cbn [fst]; exact S5.
    + unfold SIp. cbn [fst]. exact S4.
  - (* the two literal steps *)
    assert (C5 : MIN_MATCH <= ds_prev_length s4 -> ds_prev_length s4 < ds_match_length s4).
    { intros H. apply andb_false_iff in MB as [MB|MB]; [apply Z.leb_gt in MB; lia | apply Z.leb_gt in MB; lia]. }
    destruct (negb (ds_match_available s4 =? 0)) eqn:MA; cbv beta match zeta.
    + apply negb_true_iff, Z.eqb_neq in MA.
      match goal with |- context [tr_tally_lit s4 ?a] =>
        pose proof (pz_tally_lit s4 a) as T; pose proof (ZdCpPrimU.PFE_tally_lit s4 a) as TP;
        destruct (tr_tally_lit s4 a) as [t1 bf] end.
      cbn [fst] in T, TP. cbv beta match zeta.
      assert (FF : pz (if bf then flush_block_only t1 0 else t1) = pz t1
                   /\ ds_strstart (if bf then flush_block_only t1 0 else t1) = ds_strstart t1
                   /\ ds_block_start (if bf then flush_block_only t1 0 else t1) <= ds_strstart t1)
        by (destruct bf;
            [ pose proof (ZdCpPrimU.FLK_fbo t1 0) as (L1 & L2 & _); split; [apply pz_flush_block_only | first [ solve [clear - L1 L2; lia] | lia ]]
            | unfold ZdCpPrimU.PFE in TP; destruct TP as (TP1 & TP2 & _);
              split; [reflexivity | split; [reflexivity | first [ solve [clear - TP1 TP2 BS4; lia] | lia ]]] ]).
      (*     (             , BASE P3): the lias here and in S6 below on their few facts first (6.7-6.9 s u each over the whole
         context, which holds the disjunctions F41 / ML4 / PL4 / B1 that lia case-splits); the plain lia stays as the fallback *)
      remember (if bf then flush_block_only t1 0 else t1) as t2 eqn:E2. clear E2.
      destruct FF as (FF1 & FF2 & FF3).
      unfold ZdCpPrimU.PFE in TP. destruct TP as (TP1 & TP2 & _ & _).
      assert (S6 : forall o : loop_out, SIp ST LV (set_lookahead (set_strstart t2 (ds_strstart t2 + 1))
                                          (ds_lookahead (set_strstart t2 (ds_strstart t2 + 1)) - 1), o)).
      { intros o. unfold pz in FF1, T. injection FF1 as G1 G2 G3 G4 G5. injection T as K1 K2 K3 K4 K5.
        unfold SIp, SI. setters. rewrite G1, G2, G3, G4, G5, K1, K2, K3, K4, K5.
        split; [exact ML4 |]. split; [exact PL4 |]. split; [exact C5 |].
        split; [intros _; first [ solve [clear - FF2 FF3; lia] | lia ] |].
        split; [first [ solve [clear - FF2 FF3; lia] | lia ] |]. split; congruence. }
      destruct (cs_avail_out _ =? 0); apply S6.
    + apply negb_false_iff, Z.eqb_eq in MA.
      unfold SIp, SI. setters.
      split; [exact ML4 |]. split; [exact PL4 |]. split; [exact C5 |].
      split; [intros _; lia |]. split; [lia |]. split; congruence.
Qed.

(** * The returns: a slow body returns need_more only; after the loop, deflate_tail with no pending match *)
Lemma flush_block0_ret : forall s, snd (flush_block s 0) = None \/ snd (flush_block s 0) = Some need_more.
Proof. intros s. unfold flush_block. cbv zeta. destruct (_ =? 0); [right; reflexivity | left; reflexivity]. Qed.

Lemma slow_body_ret : forall s f bs, snd (deflate_slow_body s f) = LRet bs -> bs = need_more.
Proof.
  intros s f bs. unfold deflate_slow_body.
  repeat (cbv beta match zeta; first
    [ match goal with |- context [match flush_block ?x 0 with pair _ _ => _ end] =>
        let E := fresh "EF" in pose proof (flush_block0_ret x) as E;
        destruct (flush_block x 0) as [? [?|]]; cbn [snd] in E;
        [destruct E as [E|E]; [discriminate E | injection E as E; subst] | ] end
    | match goal with |- context [if ?b then _ else _] =>
        lazymatch b with true => fail | false => fail | _ => destruct b end end
    | match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end ]);
  cbn [snd]; intros H; first [discriminate H | injection H as <-; reflexivity].
Qed.

Lemma slow_loop_ret : forall n s f bs, snd (deflate_slow_loop n s f) = Some bs -> bs = need_more.
Proof.
  induction n as [|n IH]; intros s f bs H; [discriminate H |].
  cbn [deflate_slow_loop] in H.
  pose proof (slow_body_ret s f) as B. destruct (deflate_slow_body s f) as [s1 o]. cbn [snd] in B.
  destruct o as [| | b]; cbv beta match in H; [exact (IH s1 f bs H) | discriminate H |].
  cbn [snd] in H. injection H as <-. exact (B b eq_refl).
Qed.

Lemma tail_SI : forall ST LV x f, SI ST LV x -> ds_match_available x = 0 ->
  SI ST LV (fst (deflate_tail x f)) /\ ds_match_available (fst (deflate_tail x f)) = 0.
Proof.
  intros ST LV x f S M. unfold deflate_tail.
  assert (FB : forall l, SI ST LV (fst (flush_block x l)) /\ ds_match_available (fst (flush_block x l)) = 0).
  { intros l. pose proof (pz_flush_block x l) as P. pose proof (ZdCpPrimU.FLK_fb x l) as (F1 & F2 & _).
    split; [exact (SI_flush ST LV x _ S M P F1 F2) |]. unfold pz in P. injection P as P1 _ _ _ _. congruence. }
  destruct (f =? Z_FINISH).
  - (* zlib 1.4 (                 ): p5's deflate_tail tests pending / wrap in the Some case; both arms keep the state *)
    pose proof (FB 1) as R. destruct (flush_block x 1) as [y [b|]]; [destruct (negb _ || negb _)|]; exact R.
  - destruct (negb _); cbv beta match.
    + pose proof (FB 0) as R. destruct (flush_block x 0) as [y [b|]]; exact R.
    + split; [exact S | exact M].
Qed.

Theorem slow_res : forall ST LV s f, SI ST LV s ->
  SI ST LV (fst (deflate_slow s f))
  /\ (snd (deflate_slow s f) <> need_more -> ds_match_available (fst (deflate_slow s f)) = 0).
Proof.
  intros ST LV s f S0. unfold deflate_slow.
  pose proof (loop_inv (SI ST LV) deflate_slow_body (fun t g H => slow_body_SI ST LV t g H) (lz_fuel s) s f S0) as L.
  change (SI ST LV (fst (deflate_slow_loop (lz_fuel s) s f))) in L.
  pose proof (slow_loop_ret (lz_fuel s) s f) as R.
  destruct (deflate_slow_loop (lz_fuel s) s f) as [s1 r]. cbn [fst snd] in L, R.
  destruct r as [b|]; cbv beta match zeta.
  - cbn [fst snd]. split; [exact L |]. intros H. exfalso. exact (H (R b eq_refl)).
  - lazymatch goal with |- context [deflate_tail (set_insert ?y ?v) f] =>
      assert (SY : SI ST LV y /\ ds_match_available y = 0);
      [ destruct (negb (ds_match_available s1 =? 0)) eqn:MA; cbv beta match zeta;
        [ match goal with |- context [tr_tally_lit s1 ?c] =>
            pose proof (pz_tally_lit s1 c) as T; pose proof (ZdCpPrimU.PFE_tally_lit s1 c) as TP;
            destruct (tr_tally_lit s1 c) as [t1 bf] end;
          cbn [fst] in T, TP; cbv beta match;
          assert (S1 : SI ST LV t1) by exact (SI_pz_pfe ST LV s1 t1 L T TP);
          destruct S1 as (A1 & A2 & A3 & A4 & A5 & A6 & A7);
          unfold SI; setters; split; [repeat split; first [exact A1 | exact A2 | exact A3 | lia | exact A6 | exact A7
                                                           | intros HZ; exfalso; apply HZ; reflexivity] | reflexivity]
        | apply negb_false_iff, Z.eqb_eq in MA; split; [exact L | exact MA] ]
      | destruct SY as (SY & MY);
        assert (SI2 : SI ST LV (set_insert y v))
          by (apply (SI_keep ST LV y); [exact SY | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
                                        | reflexivity]);
        destruct (tail_SI ST LV (set_insert y v) f SI2 MY) as (T1 & T2);
        split; [exact T1 | intros _; exact T2] ]
    end.
Qed.
