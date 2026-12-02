(** * spec/zmodel/InfBackArrs3 — inflateBack's model does not read the state's lens / work / codes before it writes
      them, III: TABLE's helpers (g-residue,           ;        's ARRAYS_FREE)

    The two runs keep every field but the three arrays equal ([WK]); an answer pair is related by [RRb] (the same
    answer, related records).  Inside TABLE:
    - the order loops write the 19 order slots of lens with values 0..7 ([lw1_rel], [lw2_rel]);
    - [inflate_table(CODES)] then reads lens[0..18], which agree, so it gives the same code and, on success, tables
      agreeing below the extent ([back_table_am_rel], by ItCovExt's [inflate_table_rel] and [tab_ok_of_shape]);
    - CODELENS's body decodes inside that table and writes lens[have ..] with values 0..15 (InfBackArrs4's
      [codelens_body_rel]);
    - the LENS / DISTS tables read lens[0 .. nlen + ndist), which agree (InfBackArrs4's [back_tables_am_rel]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvKit
  InftreesCoverage ItCovPre ItCovIface ItCovMain ItCovExt InflateInvCov InflateInvTbl InflateInvArms5
  InfBack InflateIeq InflateIeqKit InflateIeqArms1 InflateIeqArms2 InflateIeqArms3 InfBackArrs1 InfBackArrs2.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** the arrays' lengths (inflateBackInit_'s allocation) *)
Definition AL3 (s : inflate_state) : Prop :=
  arr_len (is_lens s) = 320 /\ arr_len (is_work s) = 288 /\ arr_len (is_codes s) = 1444.

(** every field but the three arrays equal; the same call record and registers *)
Definition WK (w1 w2 : iw) : Prop :=
  w_c w2 = w_c w1 /\ w_r w2 = w_r w1 /\ w_s w2 = wa (w_s w1) (is_lens (w_s w2)) (is_work (w_s w2)) (is_codes (w_s w2)).

Definition RRb {A} (Q : A -> iw -> iw -> Prop) (a1 a2 : ares A) : Prop :=
  match a1, a2 with
  | ARun x1 w1, ARun x2 w2 => x2 = x1 /\ Q x1 w1 w2
  | ALeave w1, ALeave w2 => WK w1 w2
  | ARet rc1 w1, ARet rc2 w2 => rc2 = rc1 /\ WK w1 w2
  | _, _ => False
  end.

Lemma WK_wa : forall s L W C c r, WK (mkW s c r) (mkW (wa s L W C) c r).
Proof. intros s L W C c r. split; [reflexivity|]. split; [reflexivity|]. destruct s; reflexivity. Qed.

(** NEEDBITS in lock step inside an [RRb] goal: the left run's state [s1], the right run's [s2] *)
Ltac nb3 :=
  lazymatch goal with |- RRb _ ?A ?B =>
    match A with context [NEEDBITS ?n (mkW ?s1 ?c ?r)] =>
    match B with context [NEEDBITS n (mkW ?s2 c r)] =>
      let E := fresh "E" in let K := fresh "K" in
      destruct (NEEDBITS_free n s1 s2 c c r eq_refl) as [E K]; rewrite E; clear E;
      destruct (NEEDBITS n (mkW s1 c r)) as [[] ?w|?w|?rc ?w];
      destruct K as ([?q1 ?q2 ?q3 ?q4 ?q5 ?q6 ?q7 ?q8 ?q9] & -> & _); cbn [reput]
    end end
  end.

(** close an ALeave / ARet pair, or an ARun pair whose relation is [WK] *)
Ltac wk_close := cbn [RRb]; unfold WK; repeat split; reflexivity.

(** the right run's literal state as [wa] of the left run's *)
Ltac fold_wa :=
  lazymatch goal with |- RRb _ (?f (mkW ?S1 ?c1 ?r1)) (?f (mkW ?S2 ?c2 ?r2)) =>
    replace S2 with (wa S1 (is_lens S2) (is_work S2) (is_codes S2)) by reflexivity;
    cbn [is_lens is_work is_codes]
  end.

Lemma order_in : forall j, 0 <= j < 19 -> 0 <= arr_get order_a j < 320.
Proof. intros j Hj. pose proof (order_range j Hj). lia. Qed.

(* ------------------------------------------------------------------------ *)
(** ** TABLE's order loops *)
(* ------------------------------------------------------------------------ *)

Definition LLfacts (s1 s2 : inflate_state) : Prop :=
  AL3 s1 /\ AL3 s2 /\ 0 <= is_have s1 /\ is_mode s1 = TABLE /\ 257 <= is_nlen s1 <= 286 /\ 1 <= is_ndist s1 <= 30 /\
  is_ncode s1 <= 19 /\
  (forall j, 0 <= j < is_have s1 ->
     arr_get (is_lens s2) (arr_get order_a j) = arr_get (is_lens s1) (arr_get order_a j)
     /\ 0 <= arr_get (is_lens s1) (arr_get order_a j) <= 7).

Lemma LL_step : forall l1 l2 h v, arr_len l1 = 320 -> arr_len l2 = 320 -> 0 <= h < 19 -> 0 <= v <= 7 ->
  (forall j, 0 <= j < h -> arr_get l2 (arr_get order_a j) = arr_get l1 (arr_get order_a j)
                           /\ 0 <= arr_get l1 (arr_get order_a j) <= 7) ->
  forall j, 0 <= j < h + 1 ->
    arr_get (arr_set l2 (arr_get order_a h) v) (arr_get order_a j) = arr_get (arr_set l1 (arr_get order_a h) v) (arr_get order_a j)
    /\ 0 <= arr_get (arr_set l1 (arr_get order_a h) v) (arr_get order_a j) <= 7.
Proof.
  intros l1 l2 h v A1 A2 Hh Hv AG j Hj. rewrite !arr_get_set. unfold arr_inb. rewrite A1, A2.
  pose proof (order_in h Hh) as OH.
  replace ((0 <=? arr_get order_a h) && (arr_get order_a h <? 320)) with true
    by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  destruct (Z.eqb_spec (arr_get order_a h) (arr_get order_a j)) as [EQ|NE]; cbn [andb].
  - split; [reflexivity | exact Hv].
  - apply AG. destruct (Z.eq_dec j h) as [->|]; [congruence | lia].
Qed.

Ltac ll_rebuild A1 Aw1 Ac1 A2 Aw2 Ac2 HM HNL HND HN AG :=
  unfold LLfacts, AL3, wa; cbn [is_lens is_work is_codes is_have is_mode is_nlen is_ndist is_ncode
                                iset_codes iset_work iset_lens];
  split; [split; [rewrite arr_len_set; exact A1| split; [exact Aw1 | exact Ac1]]|];
  split; [split; [rewrite arr_len_set; exact A2| split; [exact Aw2 | exact Ac2]]|];
  split; [lia|]; split; [exact HM|]; split; [exact HNL|]; split; [exact HND|]; split; [exact HN|];
  apply LL_step; [exact A1 | exact A2 | lia | lia | exact AG].

Lemma lw1_rel : forall k s1 L2 W2 C2 c r,
  LLfacts s1 (wa s1 L2 W2 C2) -> is_have s1 <= is_ncode s1 -> is_ncode s1 - is_have s1 <= Z.of_nat k ->
  RRb (fun _ w1 w2 => WK w1 w2 /\ LLfacts (w_s w1) (w_s w2) /\ is_have (w_s w1) = is_ncode (w_s w1))
      (lenlens_while1 k (mkW s1 c r)) (lenlens_while1 k (mkW (wa s1 L2 W2 C2) c r)).
Proof.
  induction k as [|k IH]; intros s1 L2 W2 C2 c r F Hle Hk.
  { cbn [lenlens_while1 aret RRb]. split; [reflexivity|]. split; [apply WK_wa|]. cbn [w_s]. split; [exact F | lia]. }
  pose proof F as F0.
  destruct F as ((A1 & Aw1 & Ac1) & (A2 & Aw2 & Ac2) & H0 & HM & HNL & HND & HN & AG). dst s1.
  cbn [is_lens is_work is_codes is_have is_ncode is_mode is_nlen is_ndist wa iset_codes iset_work iset_lens] in *.
  cbn [lenlens_while1]. unfold wa. wred.
  destruct (Z.ltb_spec f_have f_ncode) as [LT|GE]; wred.
  - nb3; wred; [| wk_close | wk_close].
    fold_wa. apply IH; cbn [is_lens is_have is_ncode wa iset_codes iset_work iset_lens].
    + match goal with |- context [wrap16 (BITSv ?h 3)] =>
        pose proof (BITSv_root h 3 ltac:(lia)) as B3; change (2 ^ 3) with 8 in B3;
        rewrite (wrap16_id (BITSv h 3)) by lia end.
      rewrite (wrap32_id (f_have + 1)) by lia. ll_rebuild A1 Aw1 Ac1 A2 Aw2 Ac2 HM HNL HND HN AG.
    + rewrite wrap32_id by lia. lia.
    + rewrite wrap32_id by lia. lia.
  - cbn [RRb]. split; [reflexivity|]. split; [split; [reflexivity|]; split; [reflexivity| reflexivity]|].
    cbn [w_s]. split; [exact F0 | cbn [is_have is_ncode]; lia].
Qed.

Lemma lw2_rel : forall k s1 L2 W2 C2 c r,
  LLfacts s1 (wa s1 L2 W2 C2) -> is_have s1 <= 19 -> 19 - is_have s1 <= Z.of_nat k ->
  RRb (fun _ w1 w2 => WK w1 w2 /\ LLfacts (w_s w1) (w_s w2) /\ is_have (w_s w1) = 19)
      (lenlens_while2 k (mkW s1 c r)) (lenlens_while2 k (mkW (wa s1 L2 W2 C2) c r)).
Proof.
  induction k as [|k IH]; intros s1 L2 W2 C2 c r F Hle Hk.
  { cbn [lenlens_while2 aret RRb]. split; [reflexivity|]. split; [apply WK_wa|]. cbn [w_s]. split; [exact F | lia]. }
  pose proof F as F0.
  destruct F as ((A1 & Aw1 & Ac1) & (A2 & Aw2 & Ac2) & H0 & HM & HNL & HND & HN & AG). dst s1.
  cbn [is_lens is_work is_codes is_have is_ncode is_mode is_nlen is_ndist wa iset_codes iset_work iset_lens] in *.
  cbn [lenlens_while2]. unfold wa. wred.
  destruct (Z.ltb_spec f_have 19) as [LT|GE]; wred.
  - fold_wa. apply IH; cbn [is_lens is_have wa iset_codes iset_work iset_lens].
    + rewrite (wrap16_id 0) by lia. rewrite (wrap32_id (f_have + 1)) by lia.
      ll_rebuild A1 Aw1 Ac1 A2 Aw2 Ac2 HM HNL HND HN AG.
    + rewrite wrap32_id by lia. lia.
    + rewrite wrap32_id by lia. lia.
  - cbn [RRb]. split; [reflexivity|]. split; [split; [reflexivity|]; split; [reflexivity| reflexivity]|].
    cbn [w_s]. split; [exact F0 | cbn [is_have]; lia].
Qed.

(* ------------------------------------------------------------------------ *)
(** ** composing related answers *)
(* ------------------------------------------------------------------------ *)

Lemma RRb_match : forall {A B} (Q1 : A -> iw -> iw -> Prop) (Q : B -> iw -> iw -> Prop) (a1 a2 : ares A)
    (k : A -> iw -> ares B),
  RRb Q1 a1 a2 -> (forall x w1 w2, Q1 x w1 w2 -> RRb Q (k x w1) (k x w2)) ->
  RRb Q (match a1 with ARun x w => k x w | ALeave w => ALeave w | ARet rc w => ARet rc w end)
        (match a2 with ARun x w => k x w | ALeave w => ALeave w | ARet rc w => ARet rc w end).
Proof.
  intros A B Q1 Q [x1 w1|w1|rc1 w1] [x2 w2|w2|rc2 w2] k R K; cbn [RRb] in R |- *; try contradiction; [| exact R | exact R].
  destruct R as [-> R]. exact (K x1 w1 w2 R).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** TABLE's header and the code-length code *)
(* ------------------------------------------------------------------------ *)

(** the phase relation in CODELENS: the code-length code's table is valid and agrees below its extent; lens
    agree on the 19 order slots and below [have], where the first run's values are 0..15 *)
Definition CLR (w1 w2 : iw) : Prop :=
  let s1 := w_s w1 in let s2 := w_s w2 in
  WK w1 w2 /\ AL3 s1 /\ AL3 s2 /\ is_mode s1 = TABLE /\ is_lencode s1 = CDyn 0 /\
  TV CODES (is_codes s1) (is_next s1) (CDyn 0) (is_lenbits s1) /\ CAG s1 s2 /\
  0 <= is_have s1 /\ 257 <= is_nlen s1 <= 286 /\ 1 <= is_ndist s1 <= 30 /\
  (forall i, 0 <= i -> (i < 19 \/ i < is_have s1) -> arr_get (is_lens s2) i = arr_get (is_lens s1) i) /\
  (forall i, 0 <= i < is_have s1 -> 0 <= arr_get (is_lens s1) i <= 15).

(** after a [go_bad]: only the lengths are kept *)
Definition BADR (w1 w2 : iw) : Prop := WK w1 w2 /\ AL3 (w_s w1) /\ AL3 (w_s w2) /\ is_mode (w_s w1) = BAD.

(** TABLE's helper after the order loops (verbatim) *)
Definition tab_codes_k : AM bool :=
  (do s <- gs (fun s => s) ;
   let '(ret, tbl, next, lenbits, work) :=
     inflate_table CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s) in
   us (fun s => iset_work (iset_lenbits (iset_next (iset_lencode (iset_codes s tbl) (CDyn 0)) next) lenbits) work) ;;
   ur (fun r => irset_ret r ret) ;;
   if negb (ret =? 0) then go_bad MSG_invalid_code_lengths_set ;; aret false
   else us (fun s => iset_have s 0) ;; aret true)%am.

Lemma back_table_am_eq : back_table_am =
  (NEEDBITS 14 ;;
   do v <- BITS 5 ; us (fun s => iset_nlen s (v + 257)) ;; DROPBITS 5 ;;
   do v <- BITS 5 ; us (fun s => iset_ndist s (v + 1)) ;; DROPBITS 5 ;;
   do v <- BITS 4 ; us (fun s => iset_ncode s (v + 4)) ;; DROPBITS 4 ;;
   do s <- gs (fun s => s) ;
   if (286 <? is_nlen s) || (30 <? is_ndist s) then go_bad MSG_too_many_length_or_distance_symbols ;; aret false
   else
     us (fun s => iset_have s 0) ;;
     lenlens_while1 19%nat ;;
     lenlens_while2 19%nat ;;
     tab_codes_k)%am.
Proof. unfold back_table_am, tab_codes_k; reflexivity. Qed.

Lemma tab_codes_rel : forall s1 L W C c r,
  LLfacts s1 (wa s1 L W C) -> is_have s1 = 19 ->
  RRb (fun (ok : bool) w1 w2 => if ok then CLR w1 w2 else BADR w1 w2)
      (tab_codes_k (mkW s1 c r)) (tab_codes_k (mkW (wa s1 L W C) c r)).
Proof.
  intros s1 L W C c r F H19.
  destruct F as ((Al1 & Aw1 & Ac1) & (Al2 & Aw2 & Ac2) & _ & HM & HNL & HND & _ & AG).
  rewrite H19 in AG. dst s1. unfold wa in *. cbn [is_lens is_work is_codes is_have is_mode is_nlen is_ndist
    iset_codes iset_work iset_lens] in *. subst f_have f_mode.
  assert (L7 : forall s, 0 <= s < 19 -> arr_get f_lens (0 + s) = arr_get L (0 + s) /\ 0 <= arr_get f_lens (0 + s) <= 7).
  { intros s Hs. rewrite Z.add_0_l. destruct (order_cover s Hs) as (j & Hj & <-). destruct (AG j Hj) as [E R].
    split; [symmetry; exact E | exact R]. }
  assert (pN : 0 <= 19 <= 288) by lia.
  assert (pAg : forall s, 0 <= s < 19 -> arr_get f_lens (0 + s) = arr_get L (0 + s)) by (intros s Hs; apply L7; exact Hs).
  assert (pLv : forall s, 0 <= s < 19 -> 0 <= arr_get f_lens (0 + s) <= 15) by (intros s Hs; destruct (L7 s Hs); lia).
  assert (pC : CODES = CODES -> 19 <= 19 /\ 7 = 7 /\ (forall s, 0 <= s < 19 -> arr_get f_lens (0 + s) <= 7)).
  { intros _. split; [lia|]. split; [reflexivity|]. intros s Hs; destruct (L7 s Hs); lia. }
  assert (pD : CODES = DISTS -> 19 <= 32) by (intros X; discriminate X).
  assert (pB : 1 <= 7 <= 15) by lia.
  assert (p0 : 0 <= 0) by lia.
  assert (pR : 0 + it_room CODES <= arr_len f_codes) by (cbn [it_room]; lia).
  assert (pR2 : 0 + it_room CODES <= arr_len C) by (cbn [it_room]; lia).
  assert (pW : 19 <= arr_len f_work) by lia.
  assert (pW2 : 19 <= arr_len W) by lia.
  pose proof (inflate_table_rel CODES f_lens L 0 19 f_codes C 0 7 f_work W pN pAg pLv pC pD pB p0 pR pR2 pW pW2) as R1.
  pose proof (inflate_table_lengths CODES f_lens 0 19 f_codes 0 7 f_work) as LEN1. cbv zeta in LEN1.
  pose proof (inflate_table_lengths CODES L 0 19 C 0 7 W) as LEN2. cbv zeta in LEN2.
  pose proof (inflate_table_fail_shape CODES f_lens 0 19 f_codes 0 7 f_work) as FL1. cbv zeta in FL1.
  pose proof (inflate_table_fail_shape CODES L 0 19 C 0 7 W) as FL2. cbv zeta in FL2.
  pose proof (tab_ok_of_shape CODES f_lens 0 19 f_codes 0 7 f_work pN pLv pC pD pB p0 pR pW) as TS1.
  clear pAg pC pD pB pR pR2 pW pW2.
  unfold tab_codes_k; wred.
  destruct (inflate_table CODES f_lens 0 19 f_codes 0 7 f_work) as [[[[ret1 tbl1] nx1] lb1] wk1] eqn:IT1.
  destruct (inflate_table CODES L 0 19 C 0 7 W) as [[[[ret2 tbl2] nx2] lb2] wk2] eqn:IT2.
  cbn [fst snd] in R1, LEN1, LEN2, FL1, FL2, TS1. destruct R1 as [<- R1]. destruct LEN1 as [LT1 LW1].
  destruct LEN2 as [LT2 LW2]. wred.
  destruct (Z.eqb_spec ret1 0) as [R0|R0]; wred.
  - destruct (R1 R0) as (<- & <- & Hlb & _ & Hnx & AGt & _).
    destruct (TS1 R0) as (TC1 & BC1 & NX1 & _ & _). cbn [it_room] in NX1, Hnx. rewrite Z.sub_0_r in TC1.
    cbn [RRb]. split; [reflexivity|].
    unfold CLR, WK, AL3, CAG, wa. cbn [w_s w_c w_r is_mode is_lens is_work is_codes is_lencode is_next is_lenbits
      is_have is_nlen is_ndist iset_codes iset_work iset_lens].
    split; [split; [reflexivity|]; split; [reflexivity| reflexivity]|].
    split; [split; [exact Al1|]; split; [lia | lia]|].
    split; [split; [exact Al2|]; split; [lia | lia]|].
    split; [reflexivity|]. split; [reflexivity|].
    split; [exists nx1; split; [lia|]; split; [lia | exact TC1]|].
    split; [intros i Hi; symmetry; apply AGt; lia|].
    split; [lia|]. split; [exact HNL|]. split; [exact HND|].
    split; [intros i Hi [Hi'|Hi']; [destruct (L7 i ltac:(lia)) as [E _]; rewrite !Z.add_0_l in E; symmetry; exact E | lia] |].
    intros i Hi. lia.
  - destruct (FL1 R0) as [-> ->]. destruct (FL2 R0) as [-> ->].
    cbn [RRb]. split; [reflexivity|].
    unfold BADR, WK, AL3, wa. cbn [w_s w_c w_r is_mode is_lens is_work is_codes iset_codes iset_work iset_lens].
    split; [split; [reflexivity|]; split; [reflexivity| reflexivity]|].
    split; [split; [exact Al1|]; split; [lia | lia]|].
    split; [split; [exact Al2|]; split; [lia | lia]|]. reflexivity.
Qed.

(** a record pair related by [WK]: the right one is the left one with the right one's arrays *)
Lemma WK_split : forall w1 w2, WK w1 w2 ->
  w2 = mkW (wa (w_s w1) (is_lens (w_s w2)) (is_work (w_s w2)) (is_codes (w_s w2))) (w_c w1) (w_r w1).
Proof. intros [s1 c1 r1] [s2 c2 r2] (Ec & Er & Es). cbn in *. subst. rewrite <- Es. reflexivity. Qed.

Lemma LLfacts_wa : forall s1 s2, LLfacts s1 s2 ->
  s2 = wa s1 (is_lens s2) (is_work s2) (is_codes s2) -> LLfacts s1 (wa s1 (is_lens s2) (is_work s2) (is_codes s2)).
Proof. intros s1 s2 F E. rewrite <- E. exact F. Qed.

Lemma back_table_am_rel : forall s1 L W C c r, is_mode s1 = TABLE -> AL3 s1 -> AL3 (wa s1 L W C) ->
  RRb (fun (ok : bool) w1 w2 => if ok then CLR w1 w2 else BADR w1 w2)
      (back_table_am (mkW s1 c r)) (back_table_am (mkW (wa s1 L W C) c r)).
Proof.
  intros s1 L W C c r HM AL1 AL2. rewrite back_table_am_eq.
  destruct AL1 as (Al1 & Aw1 & Ac1). destruct AL2 as (Al2 & Aw2 & Ac2).
  dst s1. unfold wa in *. cbn [is_lens is_work is_codes is_mode iset_codes iset_work iset_lens] in *. subst f_mode.
  wred. nb3; wred; [| wk_close | wk_close].
  pose proof (BITSv_root q5 5 ltac:(lia)) as B1. pose proof (BITSv_root (Z.shiftr q5 5) 5 ltac:(lia)) as B2.
  pose proof (BITSv_root (Z.shiftr (Z.shiftr q5 5) 5) 4 ltac:(lia)) as B3.
  change (2 ^ 5) with 32 in B1, B2. change (2 ^ 4) with 16 in B3.
  destruct ((286 <? BITSv q5 5 + 257) || (30 <? BITSv (Z.shiftr q5 5) 5 + 1)) eqn:TM; wred.
  { cbn [RRb]. split; [reflexivity|]. unfold BADR, WK, AL3, wa.
    cbn [w_s w_c w_r is_mode is_lens is_work is_codes iset_codes iset_work iset_lens].
    split; [split; [reflexivity|]; split; [reflexivity| reflexivity]|].
    split; [split; [exact Al1|]; split; [exact Aw1 | exact Ac1]|].
    split; [split; [exact Al2|]; split; [exact Aw2 | exact Ac2]|]. reflexivity. }
  apply Bool.orb_false_elim in TM. destruct TM as [T1 T2]. apply Z.ltb_ge in T1. apply Z.ltb_ge in T2.
  lazymatch goal with |- RRb _ (match lenlens_while1 19 (mkW ?S1 ?c ?r) with _ => _ end)
                              (match lenlens_while1 19 (mkW ?S2 ?c ?r) with _ => _ end) =>
    replace S2 with (wa S1 L W C) by reflexivity end.
  eapply RRb_match.
  { apply lw1_rel; unfold LLfacts, AL3, wa;
      cbn [is_lens is_work is_codes is_have is_ncode is_mode is_nlen is_ndist iset_codes iset_work iset_lens].
    - split; [split; [exact Al1| split; [exact Aw1 | exact Ac1]]|].
      split; [split; [exact Al2| split; [exact Aw2 | exact Ac2]]|].
      split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|]. intros j Hj; lia.
    - lia.
    - cbn [Z.of_nat Pos.of_succ_nat]. lia. }
  intros [] w1 w2 (WK1 & F1 & H1). destruct w1 as [s1x c1x r1x].
  rewrite (WK_split _ w2 WK1). pose proof (LLfacts_wa _ _ F1 (proj2 (proj2 WK1))) as F1'.
  cbn [w_s w_c w_r] in F1, F1', H1 |- *.
  eapply RRb_match.
  { apply lw2_rel; [exact F1' | destruct F1 as (_ & _ & _ & _ & _ & _ & HN & _); lia |].
    destruct F1 as (_ & _ & H0 & _). cbn [Z.of_nat Pos.of_succ_nat]. lia. }
  intros [] w3 w4 (WK3 & F3 & H3). destruct w3 as [s3 c3 r3].
  rewrite (WK_split _ w4 WK3). pose proof (LLfacts_wa _ _ F3 (proj2 (proj2 WK3))) as F3'.
  cbn [w_s w_c w_r] in F3, F3', H3 |- *.
  apply tab_codes_rel; [exact F3' | exact H3].
Qed.
