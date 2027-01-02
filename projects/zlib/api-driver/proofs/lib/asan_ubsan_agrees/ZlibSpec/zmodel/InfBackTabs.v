(** * spec/zmodel/InfBackTabs — BK_TABS: the table facts through inflateBack's TABLE case (g-residue,           ;
             's E24b piece of       , over        's InfBackClinv)

    The inflateBack twins of inflate's LENLENS / CODELENS invariant steps (InflateInvArms7's [P_LENLENS],
    InflateInvArms6's [P_CODELENS]), one run, no pinv:
    - [back_table_clinv]: TABLE's header, the order loops ([lw1_one], [lw2_one]: lens' order slots 0..7, ARRB
      kept) and the code-length code ([tab_codes_one]: [tab_ok_of_shape] / [rep_ok_of_shape], and [lenbits <= 7]
      because the CODES table's extent is at most 128) establish [bk_clinv] with [have = 0];
    - [codelens_body_clinv]: CODELENS's body writes lens[have ..] with values 0..15 (a literal, or InfBackArrs4's
      [lrepeat_inv] for a repeat; ARRB through [lrep_arrb_eq]) and keeps the code-length table, so [bk_clinv] holds
      after every answer, BAD ones included;
    - [back_tables_ok]: at LEN the literal / length and distance tables are valid and replayable ([tables_ok],
      [tables_rep]), as in InflateInvArms6's [P_CODELENS], with the lengths and ARRB. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvKit
  InftreesCoverage ItCovPre ItCovIface ItCovMain ItCovExt InflateInvCov InflateInvTbl InflateInvArms5 InflateInvArms6
  InfBack InflateIeq InflateIeqKit InflateIeqArms1 InflateIeqArms2 InflateIeqArms3 InfBackArrs1 InfBackArrs2 InfBackArrs3
  InfBackArrs4 InfBackArrs5 InfBackClinv.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** an answer's record, when it runs on *)
Definition apost1 {A} (Q : A -> iw -> Prop) (a : ares A) : Prop :=
  match a with ARun x w => Q x w | _ => True end.

Lemma post_match : forall {A B} (Q : A -> iw -> Prop) (R : B -> iw -> Prop) (a : ares A) (k : A -> iw -> ares B),
  apost1 Q a -> (forall x w, Q x w -> apost1 R (k x w)) ->
  apost1 R (match a with ARun x w => k x w | ALeave w => ALeave w | ARet rc w => ARet rc w end).
Proof. intros A B Q R [x w|w|rc w] k H K; cbn [apost1] in *; [exact (K x w H) | exact I | exact I]. Qed.

(** a CODES table fills at most 128 entries, so its root has at most 7 bits *)
Lemma pow_le7 : forall b, 1 <= b -> 2 ^ b <= 128 -> b <= 7.
Proof.
  intros b H1 H2. destruct (Z.le_gt_cases b 7) as [H|H]; [exact H|].
  assert (P : 2 ^ 8 <= 2 ^ b) by (apply Z.pow_le_mono_r; lia). change (2 ^ 8) with 256 in P. lia.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** the order loops, one run *)
(* ------------------------------------------------------------------------ *)

Definition LL1 (s : inflate_state) : Prop :=
  AL3 s /\ ARRB (is_lens s) (is_work s) (is_codes s) /\ 0 <= is_have s /\ 257 <= is_nlen s <= 286 /\
  1 <= is_ndist s <= 30 /\ is_ncode s <= 19 /\
  (forall j, 0 <= j < is_have s -> 0 <= arr_get (is_lens s) (arr_get order_a j) <= 7).

Lemma LL1_step : forall l h v, arr_len l = 320 -> 0 <= h < 19 -> 0 <= v <= 7 ->
  (forall j, 0 <= j < h -> 0 <= arr_get l (arr_get order_a j) <= 7) ->
  forall j, 0 <= j < h + 1 -> 0 <= arr_get (arr_set l (arr_get order_a h) v) (arr_get order_a j) <= 7.
Proof.
  intros l h v A Hh Hv AG j Hj. rewrite arr_get_set. unfold arr_inb. rewrite A.
  pose proof (order_in h Hh) as OH.
  replace ((0 <=? arr_get order_a h) && (arr_get order_a h <? 320)) with true
    by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  destruct (Z.eqb_spec (arr_get order_a h) (arr_get order_a j)) as [EQ|NE]; cbn [andb]; [exact Hv|].
  apply AG. destruct (Z.eq_dec j h) as [->|]; [congruence | lia].
Qed.

Lemma lw1_one : forall k s c r, LL1 s -> is_have s <= is_ncode s -> is_ncode s - is_have s <= Z.of_nat k ->
  apost1 (fun _ w' => LL1 (w_s w') /\ is_have (w_s w') = is_ncode (w_s w')) (lenlens_while1 k (mkW s c r)).
Proof.
  induction k as [|k IH]; intros s c r F Hle Hk.
  { cbn [lenlens_while1 aret apost1 w_s]. split; [exact F | lia]. }
  pose proof F as F0.
  destruct F as ((A1 & Aw1 & Ac1) & AR & H0 & HNL & HND & HN & AG). dst s.
  cbn [is_lens is_work is_codes is_have is_ncode is_nlen is_ndist] in *.
  cbn [lenlens_while1]. wred.
  destruct (Z.ltb_spec f_have f_ncode) as [LT|GE]; wred.
  - nb1; wred; [| exact I | exact I].
    match goal with |- context [wrap16 (BITSv ?h 3)] =>
      pose proof (BITSv_root h 3 ltac:(lia)) as B3; change (2 ^ 3) with 8 in B3;
      rewrite (wrap16_id (BITSv h 3)) by lia end.
    rewrite (wrap32_id (f_have + 1)) by lia.
    apply IH; cbn [is_lens is_work is_codes is_have is_ncode is_nlen is_ndist]; [| lia | lia].
    unfold LL1, AL3; cbn [is_lens is_work is_codes is_have is_ncode is_nlen is_ndist].
    split; [split; [rewrite arr_len_set; exact A1 | split; [exact Aw1 | exact Ac1]]|].
    split; [apply ARRB_lens_set; [exact AR | change (2 ^ 16) with 65536; lia]|].
    split; [lia|]. split; [exact HNL|]. split; [exact HND|]. split; [exact HN|].
    apply LL1_step; [exact A1 | lia | lia | exact AG].
  - cbn [apost1 w_s]. split; [exact F0 | cbn [is_have is_ncode]; lia].
Qed.

Lemma lw2_one : forall k s c r, LL1 s -> is_have s <= 19 -> 19 - is_have s <= Z.of_nat k ->
  apost1 (fun _ w' => LL1 (w_s w') /\ is_have (w_s w') = 19) (lenlens_while2 k (mkW s c r)).
Proof.
  induction k as [|k IH]; intros s c r F Hle Hk.
  { cbn [lenlens_while2 aret apost1 w_s]. split; [exact F | lia]. }
  pose proof F as F0.
  destruct F as ((A1 & Aw1 & Ac1) & AR & H0 & HNL & HND & HN & AG). dst s.
  cbn [is_lens is_work is_codes is_have is_ncode is_nlen is_ndist] in *.
  cbn [lenlens_while2]. wred.
  destruct (Z.ltb_spec f_have 19) as [LT|GE]; wred.
  - rewrite (wrap16_id 0) by lia. rewrite (wrap32_id (f_have + 1)) by lia.
    apply IH; cbn [is_lens is_work is_codes is_have is_ncode is_nlen is_ndist]; [| lia | lia].
    unfold LL1, AL3; cbn [is_lens is_work is_codes is_have is_ncode is_nlen is_ndist].
    split; [split; [rewrite arr_len_set; exact A1 | split; [exact Aw1 | exact Ac1]]|].
    split; [apply ARRB_lens_set; [exact AR | change (2 ^ 16) with 65536; lia]|].
    split; [lia|]. split; [exact HNL|]. split; [exact HND|]. split; [exact HN|].
    apply LL1_step; [exact A1 | lia | lia | exact AG].
  - cbn [apost1 w_s]. split; [exact F0 | cbn [is_have]; lia].
Qed.

(* ------------------------------------------------------------------------ *)
(** ** the code-length code's table *)
(* ------------------------------------------------------------------------ *)

Lemma tab_codes_one : forall s c r, LL1 s -> is_have s = 19 ->
  apost1 (fun (ok : bool) w' => ok = true -> bk_clinv (w_s w') /\ is_have (w_s w') = 0) (tab_codes_k (mkW s c r)).
Proof.
  intros s c r F H19.
  destruct F as ((Al1 & Aw1 & Ac1) & AR & _ & HNL & HND & _ & AG). rewrite H19 in AG.
  dst s. cbn [is_lens is_work is_codes is_have is_nlen is_ndist] in *. subst f_have.
  assert (L7 : forall s, 0 <= s < 19 -> 0 <= arr_get f_lens (0 + s) <= 7).
  { intros s Hs. rewrite Z.add_0_l. destruct (order_cover s Hs) as (j & Hj & <-). apply AG. exact Hj. }
  assert (pN : 0 <= 19 <= 288) by lia.
  assert (pLv : forall s, 0 <= s < 19 -> 0 <= arr_get f_lens (0 + s) <= 15) by (intros s Hs; destruct (L7 s Hs); lia).
  assert (pC : CODES = CODES -> 19 <= 19 /\ 7 = 7 /\ (forall s, 0 <= s < 19 -> arr_get f_lens (0 + s) <= 7)).
  { intros _. split; [lia|]. split; [reflexivity|]. intros s Hs; destruct (L7 s Hs); lia. }
  assert (pD : CODES = DISTS -> 19 <= 32) by (intros X; discriminate X).
  assert (pB : 1 <= 7 <= 15) by lia.
  assert (p0 : 0 <= 0) by lia.
  assert (pR : 0 + it_room CODES <= arr_len f_codes) by (cbn [it_room]; lia).
  assert (pW : 19 <= arr_len f_work) by lia.
  pose proof (inflate_table_lengths CODES f_lens 0 19 f_codes 0 7 f_work) as LEN1. cbv zeta in LEN1.
  pose proof (tab_ok_of_shape CODES f_lens 0 19 f_codes 0 7 f_work pN pLv pC pD pB p0 pR pW) as TS1.
  pose proof (rep_ok_of_shape CODES f_lens 0 19 f_codes 0 7 f_work pN pLv pC pD pB p0 pR pW) as RS1.
  pose proof (ARRB_table CODES f_lens 0 19 f_codes 0 7 f_work AR Ac1 Aw1) as AR1.
  unfold tab_codes_k. wred.
  destruct (inflate_table CODES f_lens 0 19 f_codes 0 7 f_work) as [[[[ret1 tbl1] nx1] lb1] wk1] eqn:IT1.
  cbn [fst snd] in LEN1, TS1, RS1. destruct LEN1 as [LT1 LW1]. destruct AR1 as (AR1 & _ & _ & _). wred.
  destruct (Z.eqb_spec ret1 0) as [R0|R0]; wred.
  - destruct (TS1 R0) as (TC1 & BC1 & NX1 & _ & _). cbn [it_room] in NX1. rewrite Z.sub_0_r in TC1.
    specialize (RS1 R0).
    cbn [apost1 w_s]. intros _. split; [| reflexivity].
    unfold bk_clinv. cbn [is_nlen is_ndist is_have is_lens is_work is_codes is_lenbits is_lencode is_next].
    split; [exact HNL|]. split; [exact HND|]. split; [lia|].
    split; [unfold ctab_ok; cbn [is_lencode is_lenbits is_next is_codes]; apply ctab_okf_intro; [lia | exact TC1]|].
    split; [unfold ctab_rep; cbn [is_codes is_lencode is_lenbits]; exact RS1|].
    split; [split; [lia | apply pow_le7; lia]|].
    split; [intros i Hi; lia|].
    split; [exact Al1|]. split; [lia|]. split; [lia|]. exact AR1.
  - cbn [apost1]. intros X. discriminate X.
Qed.

Lemma back_table_clinv : forall (w w' : iw),
  arr_len (is_lens (w_s w)) = 320 -> arr_len (is_work (w_s w)) = 288 -> arr_len (is_codes (w_s w)) = 1444 ->
  ARRB (is_lens (w_s w)) (is_work (w_s w)) (is_codes (w_s w)) ->
  back_table_am w = ARun true w' -> bk_clinv (w_s w') /\ is_have (w_s w') = 0.
Proof.
  intros w w' A1 A2 A3 AR E.
  enough (G : apost1 (fun (ok : bool) w' => ok = true -> bk_clinv (w_s w') /\ is_have (w_s w') = 0) (back_table_am w))
    by (rewrite E in G; exact (G eq_refl)).
  destruct w as [s c r]. cbn [w_s] in A1, A2, A3, AR. rewrite back_table_am_eq.
  dst s. cbn [is_lens is_work is_codes] in *. wred.
  nb1; wred; [| exact I | exact I].
  repeat match goal with |- context [BITSv ?h ?n] =>
    lazymatch goal with
    | _ : 0 <= BITSv h n < _ |- _ => fail
    | _ => pose proof (BITSv_root h n ltac:(lia))
    end
  end.
  match goal with |- context [if (286 <? ?a) || (30 <? ?b) then _ else _] =>
    destruct ((286 <? a) || (30 <? b)) eqn:TM end; wred.
  { cbn [apost1]. intros X. discriminate X. }
  apply Bool.orb_false_elim in TM. destruct TM as [T1 T2]. apply Z.ltb_ge in T1. apply Z.ltb_ge in T2.
  eapply post_match.
  { apply lw1_one; unfold LL1, AL3; cbn [is_lens is_work is_codes is_have is_ncode is_nlen is_ndist].
    - split; [split; [exact A1 | split; [exact A2 | exact A3]]|]. split; [exact AR|].
      split; [lia|]. split; [change (2 ^ 5) with 32 in *; lia|]. split; [change (2 ^ 5) with 32 in *; lia|].
      split; [change (2 ^ 4) with 16 in *; lia|]. intros j Hj; lia.
    - lia.
    - cbn [Z.of_nat Pos.of_succ_nat]. change (2 ^ 4) with 16 in *. lia. }
  intros [] w2 (F2 & H2). destruct w2 as [s2 c2 r2]. cbn [w_s] in F2, H2.
  eapply post_match.
  { apply lw2_one; [exact F2 | destruct F2 as (_ & _ & _ & _ & _ & HN & _); lia |].
    destruct F2 as (_ & _ & Hh0 & _). cbn [Z.of_nat Pos.of_succ_nat]. lia. }
  intros [] w3 (F3 & H3). destruct w3 as [s3 c3 r3]. cbn [w_s] in F3, H3.
  exact (tab_codes_one s3 c3 r3 F3 H3).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** CODELENS's body *)
(* ------------------------------------------------------------------------ *)

(** a repeat keeps ARRB *)
Lemma lrep_arrb_eq : forall n B st l' h' c' W C, ARRB (fst (fst st)) W C ->
  loopZ n (lrstep B) st = (l', h', c') -> ARRB l' W C.
Proof.
  intros n B st l' h' c' W C H E.
  assert (G : ARRB (fst (fst (loopZ n (lrstep B) st))) W C).
  { apply (loopZ_inv (fun st => ARRB (fst (fst st)) W C)); [exact H|].
    intros [[l h] k] Hs. cbn [fst snd lrstep] in *. destruct (negb (k =? 0)); cbn [fst snd]; [|exact Hs].
    apply ARRB_lens_set; [exact Hs | apply wrap16_range]. }
  rewrite E in G. exact G.
Qed.

(** a repeat's tail, one run: the "too many" check, then the repeat *)
Ltac rep1 CL0 HB AL AR HLV HNL HND CTOK CREP HLB AW AC :=
  match goal with |- context [if ?nl + ?nd <? ?hv + ?cp then _ else _] =>
    destruct (Z.ltb_spec (nl + nd) (hv + cp)) as [OV|OK]; wred;
    [ cbn [apost1 w_s]; exact CL0 | ];
    rewrite lens_repeat_eq; wred;
    match goal with |- context [loopZ cp (lrstep ?Bv) (?l0, hv, cp)] =>
      let EL := fresh "EL" in let RI := fresh "RI" in let RA := fresh "RA" in
      pose proof (lrepeat_inv cp Bv l0 hv HB AL ltac:(lia) ltac:(lia) ltac:(lia) HLV) as RI;
      destruct (loopZ cp (lrstep Bv) (l0, hv, cp)) as [[l' h'] c'] eqn:EL;
      pose proof (RINV_eq _ _ _ _ RI EL) as RI'; clear RI; cbn [RINV] in RI';
      pose proof (lrep_arrb_eq cp Bv (l0, hv, cp) l' h' c' _ _ AR EL) as RA;
      destruct RI' as (RI1 & RI2 & RI3 & RI4 & RI5 & RI6);
      cbn [apost1 w_s]; unfold bk_clinv; cbn [is_nlen is_ndist is_have is_lens is_work is_codes];
      split; [exact HNL|]; split; [exact HND|]; split; [lia|];
      split; [exact CTOK|]; split; [exact CREP|]; split; [exact HLB|];
      split; [exact RI6|]; split; [exact RI4|]; split; [exact AW|]; split; [exact AC | exact RA]
    end
  end.

Lemma codelens_body_clinv : forall (w w' : iw) (c : bool),
  bk_clinv (w_s w) -> is_have (w_s w) < is_nlen (w_s w) + is_ndist (w_s w) ->
  codelens_body w = ARun c w' -> bk_clinv (w_s w').
Proof.
  intros w w' c0 CL HLT E.
  enough (G : apost1 (fun _ w' => bk_clinv (w_s w')) (codelens_body w)) by (rewrite E in G; exact G).
  destruct w as [s c r]. cbn [w_s] in CL, HLT.
  dst s. pose proof CL as CL0.
  destruct CL as (HNL & HND & HH & CTOK & CREP & HLB & HLV & AL & AW & AC & AR).
  cbn [is_nlen is_ndist is_have is_lens is_work is_codes is_lenbits] in HNL, HND, HH, HLB, HLV, AL, AW, AC, AR, HLT.
  unfold codelens_body. wred.
  dc1; wred; [| exact I | exact I].
  pose proof (code_val_bound here) as CVB.
  destruct (Z.ltb_spec (code_val here) 16) as [V16|V16]; wred.
  { cbn [apost1 w_s]. rewrite (wrap32_id (f_have + 1)) by lia. rewrite (wrap16_id (code_val here)) by lia.
    unfold bk_clinv. cbn [is_nlen is_ndist is_have is_lens is_work is_codes].
    split; [exact HNL|]. split; [exact HND|]. split; [lia|].
    split; [exact CTOK|]. split; [exact CREP|]. split; [exact HLB|].
    split.
    { intros i Hi. rewrite arr_get_set. unfold arr_inb. rewrite AL.
      destruct (Z.eqb_spec f_have i) as [<-|NE]; cbn [andb].
      - replace ((0 <=? f_have) && (f_have <? 320)) with true
          by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia). lia.
      - apply HLV. lia. }
    split; [rewrite arr_len_set; exact AL|]. split; [exact AW|]. split; [exact AC|].
    apply ARRB_lens_set; [exact AR | lia]. }
  destruct (code_val here =? 16) eqn:E16; wred.
  { nb1; wred; [| exact I | exact I].
    destruct (Z.eqb_spec f_have 0) as [Z0|NZ]; wred.
    { cbn [apost1 w_s]. exact CL0. }
    pose proof (HLV (f_have - 1) ltac:(lia)) as RB.
    match goal with |- context [BITSv ?h 2] => pose proof (BITSv_root h 2 ltac:(lia)) as B2; change (2 ^ 2) with 4 in B2 end.
    rep1 CL0 RB AL AR HLV HNL HND CTOK CREP HLB AW AC. }
  destruct (code_val here =? 17) eqn:E17; wred.
  { nb1; wred; [| exact I | exact I].
    match goal with |- context [BITSv ?h 3] => pose proof (BITSv_root h 3 ltac:(lia)) as B3; change (2 ^ 3) with 8 in B3 end.
    assert (RB : 0 <= 0 <= 15) by lia.
    rep1 CL0 RB AL AR HLV HNL HND CTOK CREP HLB AW AC. }
  nb1; wred; [| exact I | exact I].
  match goal with |- context [BITSv ?h 7] => pose proof (BITSv_root h 7 ltac:(lia)) as B7; change (2 ^ 7) with 128 in B7 end.
  assert (RB : 0 <= 0 <= 15) by lia.
  rep1 CL0 RB AL AR HLV HNL HND CTOK CREP HLB AW AC.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** TABLE's last helper: the literal / length and distance tables at LEN *)
(* ------------------------------------------------------------------------ *)

Lemma back_tables_ok : forall (w w' : iw),
  bk_clinv (w_s w) -> is_nlen (w_s w) + is_ndist (w_s w) <= is_have (w_s w) ->
  back_tables_am w = ARun tt w' -> is_mode (w_s w') = LEN ->
  tables_ok (w_s w') = true /\ tables_rep (w_s w')
  /\ arr_len (is_lens (w_s w')) = 320 /\ arr_len (is_work (w_s w')) = 288 /\ arr_len (is_codes (w_s w')) = 1444
  /\ ARRB (is_lens (w_s w')) (is_work (w_s w')) (is_codes (w_s w')).
Proof.
  intros w w' CL HV E HM.
  enough (G : apost1 (fun _ w' => is_mode (w_s w') = LEN ->
                 tables_ok (w_s w') = true /\ tables_rep (w_s w')
                 /\ arr_len (is_lens (w_s w')) = 320 /\ arr_len (is_work (w_s w')) = 288
                 /\ arr_len (is_codes (w_s w')) = 1444 /\ ARRB (is_lens (w_s w')) (is_work (w_s w')) (is_codes (w_s w')))
              (back_tables_am w)) by (rewrite E in G; exact (G HM)).
  destruct w as [s c r]. cbn [w_s] in CL, HV. dst s.
  destruct CL as (HNL & HND & HH & _ & _ & _ & QL15 & Al & Aw & Ac & AR).
  cbn [is_nlen is_ndist is_have is_lens is_work is_codes] in HNL, HND, HH, QL15, Al, Aw, Ac, AR, HV.
  unfold back_tables_am. wred.
  destruct (Z.eqb_spec f_mode BAD) as [MB|MB]; wred.
  { cbn [apost1 w_s is_mode]. intros X. rewrite MB in X. unfold BAD, LEN in X. discriminate X. }
  destruct (Z.eqb_spec (arr_get f_lens 256) 0) as [E256|E256]; wred.
  { cbn [apost1 w_s is_mode]. intros X. unfold BAD, LEN in X. discriminate X. }
  (* the literal/length table *)
  pose proof (inflate_table_lengths LENS f_lens 0 f_nlen f_codes 0 9 f_work) as LEN1. cbv zeta in LEN1.
  pose proof (inflate_table_fail_shape LENS f_lens 0 f_nlen f_codes 0 9 f_work) as FL1. cbv zeta in FL1.
  pose proof (tab_ok_of_shape LENS f_lens 0 f_nlen f_codes 0 9 f_work ltac:(lia)
                ltac:(intros s Hs; rewrite Z.add_0_l; apply QL15; lia)
                ltac:(intros X; discriminate X) ltac:(intros X; discriminate X) ltac:(lia) ltac:(lia)
                ltac:(cbn [it_room]; unfold ENOUGH_LENS; rewrite Ac; lia) ltac:(rewrite Aw; lia)) as TS1.
  pose proof (rep_ok_of_shape LENS f_lens 0 f_nlen f_codes 0 9 f_work ltac:(lia)
                ltac:(intros s Hs; rewrite Z.add_0_l; apply QL15; lia)
                ltac:(intros X; discriminate X) ltac:(intros X; discriminate X) ltac:(lia) ltac:(lia)
                ltac:(cbn [it_room]; unfold ENOUGH_LENS; rewrite Ac; lia) ltac:(rewrite Aw; lia)) as RS1.
  pose proof (ARRB_table LENS f_lens 0 f_nlen f_codes 0 9 f_work AR Ac Aw) as AR1.
  destruct (inflate_table LENS f_lens 0 f_nlen f_codes 0 9 f_work) as [[[[ret1 tbl1] next1] lb1] work1] eqn:IT1.
  cbn [fst snd] in LEN1, FL1, TS1, RS1. destruct LEN1 as [LT1 LW1]. destruct AR1 as (AR1 & _ & _ & _). wred.
  destruct (Z.eqb_spec ret1 0) as [R1|R1]; wred.
  2:{ cbn [apost1 w_s is_mode]. intros X. unfold BAD, LEN in X. discriminate X. }
  destruct (TS1 R1) as (TL1 & BL1 & NX1 & _ & OUT1). cbn [it_room] in NX1. unfold ENOUGH_LENS in NX1.
  specialize (RS1 R1).
  (* the distance table *)
  pose proof (inflate_table_lengths DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1) as LEN2. cbv zeta in LEN2.
  pose proof (inflate_table_fail_shape DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1) as FL2. cbv zeta in FL2.
  pose proof (tab_ok_of_shape DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1 ltac:(lia)
                ltac:(intros s Hs; apply QL15; lia)
                ltac:(intros X; discriminate X) ltac:(intros _; lia) ltac:(lia) ltac:(lia)
                ltac:(cbn [it_room]; unfold ENOUGH_DISTS; rewrite LT1, Ac; lia) ltac:(rewrite LW1, Aw; lia)) as TS2.
  pose proof (rep_ok_of_shape DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1 ltac:(lia)
                ltac:(intros s Hs; apply QL15; lia)
                ltac:(intros X; discriminate X) ltac:(intros _; lia) ltac:(lia) ltac:(lia)
                ltac:(cbn [it_room]; unfold ENOUGH_DISTS; rewrite LT1, Ac; lia) ltac:(rewrite LW1, Aw; lia)) as RS2.
  pose proof (ARRB_table DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1 AR1 ltac:(rewrite LT1; exact Ac)
                ltac:(rewrite LW1; exact Aw)) as AR2.
  destruct (inflate_table DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1) as [[[[ret2 tbl2] next2] db2] work2] eqn:IT2.
  cbn [fst snd] in LEN2, FL2, TS2, RS2. destruct LEN2 as [LT2 LW2]. destruct AR2 as (AR2 & _ & _ & _). wred.
  destruct (Z.eqb_spec ret2 0) as [R2|R2]; wred.
  2:{ cbn [apost1 w_s is_mode]. intros X. unfold BAD, LEN in X. discriminate X. }
  destruct (TS2 R2) as (TD2 & BD2 & NX2 & _ & OUT2). cbn [it_room] in NX2. unfold ENOUGH_DISTS in NX2.
  specialize (RS2 R2).
  assert (TL2 : tab_ok LENS (cat tbl2 (CDyn 0)) lb1 next1 = true).
  { apply (tab_ok_ext LENS (cat tbl1 (CDyn 0))). 2:{ replace next1 with (next1 - 0) by lia. exact TL1. }
    intros i Hi. cbn [cat]. Transparent cat. unfold cat. apply OUT2. lia. }
  assert (TOK : tables_okf (CDyn 0) (CDyn next1) lb1 db2 next2 tbl2 = true).
  { apply tables_okf_dyn_intro; [lia | lia | exact TL2 | exact TD2]. }
  assert (RL2 : rep_ok (cat tbl2 (CDyn 0)) lb1).
  { apply (rep_ok_ext LENS (cat tbl1 (CDyn 0)) _ lb1 (next1 - 0) TL1); [| exact RS1].
    intros i Hi. Transparent cat. unfold cat. apply OUT2. lia. }
  cbn [apost1 w_s]. intros _.
  unfold tables_ok, tables_rep. cbn [is_lencode is_distcode is_lenbits is_distbits is_next is_codes is_lens is_work].
  split; [exact TOK|]. split; [split; [exact RL2 | exact RS2]|].
  split; [exact Al|]. split; [lia|]. split; [lia|]. exact AR2.
Qed.
