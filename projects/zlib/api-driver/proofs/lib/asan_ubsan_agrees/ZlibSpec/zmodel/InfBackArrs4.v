(** * spec/zmodel/InfBackArrs4 — inflateBack's model does not read the state's lens / work / codes before it writes
      them, IV: CODELENS's body and TABLE's last helper (g-residue,           ;        's ARRAYS_FREE)

    - [codelens_body_rel]: CODELENS's body decodes inside the code-length code's table (valid, agreeing below its
      extent: [CLR]) and writes lens[have ..] with values 0..15, so [CLR] is kept and [have] grows;
    - [back_tables_am_rel]: the literal / length and distance tables read lens[0 .. nlen + ndist), which agree, so
      they give the same codes and, on success, valid tables agreeing below the new extent: LEN's [LV]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvKit
  InftreesCoverage ItCovPre ItCovIface ItCovMain ItCovExt InflateInvCov InflateInvTbl InflateInvArms5
  InfBack InflateIeq InflateIeqKit InflateIeqArms1 InflateIeqArms2 InflateIeqArms3 InfBackArrs1 InfBackArrs2 InfBackArrs3.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** a decode in lock step inside an [RRb] goal *)
Ltac dc3 hc :=
  lazymatch goal with |- RRb _ ?A ?B =>
    match A with context [DECODE_k ?k ?p ?ix ?nd (mkW ?s1 ?c ?r)] =>
    match B with context [DECODE_k k p ix nd (mkW ?s2 c r)] =>
      let HC := fresh "HC" in
      assert (HC : forall h, code_at s2 p (ix h) = code_at s1 p (ix h)); [hc | ];
      let E := fresh "E" in let K := fresh "K" in
      destruct (DECODE_k_par k p ix nd s1 s2 c c r eq_refl HC) as [E K]; rewrite E; clear E HC;
      destruct (DECODE_k k p ix nd (mkW s1 c r)) as [?here ?w|?w|?rc ?w];
      [destruct K as (?hq & [?q1 ?q2 ?q3 ?q4 ?q5 ?q6 ?q7 ?q8 ?q9] & ?Hhere & -> & _)
      | destruct K as ([?q1 ?q2 ?q3 ?q4 ?q5 ?q6 ?q7 ?q8 ?q9] & -> & _)
      | destruct K as ([?q1 ?q2 ?q3 ?q4 ?q5 ?q6 ?q7 ?q8 ?q9] & -> & _)];
      cbn [reput]
    end end
  end.

(* ------------------------------------------------------------------------ *)
(** ** the repeat loop keeps the lens values 0..15 and moves [have] on *)
(* ------------------------------------------------------------------------ *)

Definition RINV (h copy : Z) (st : arr * Z * Z) : Prop :=
  let '(l, hh, cc) := st in
  h + 1 <= hh /\ hh + cc = h + copy /\ 0 <= cc /\ arr_len l = 320 /\ h + copy <= 320
  /\ (forall i, 0 <= i < hh -> 0 <= arr_get l i <= 15).

Lemma lrepeat_inv : forall copy B l h, 0 <= B <= 15 -> arr_len l = 320 -> 0 <= h -> 1 <= copy -> h + copy <= 320 ->
  (forall i, 0 <= i < h -> 0 <= arr_get l i <= 15) ->
  RINV h copy (loopZ copy (lrstep B) (l, h, copy)).
Proof.
  intros copy B l h HB HL H0 HC HF HR.
  assert (Hstep : loopZ copy (lrstep B) (l, h, copy)
                  = loopZ (copy - 1) (lrstep B) (arr_set l h (wrap16 B), wrap32 (h + 1), wrap32 (copy - 1))).
  { unfold loopZ at 1. rewrite iterZ_step by lia. cbn [lrstep].
    replace (negb (copy =? 0)) with true by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia). reflexivity. }
  rewrite Hstep. rewrite (wrap32_id (h + 1)) by lia. rewrite (wrap32_id (copy - 1)) by lia. rewrite (wrap16_id B) by lia.
  pose (R := fun a b : arr * Z * Z => a = b /\ RINV h copy a).
  enough (G : R (loopZ (copy - 1) (lrstep B) (arr_set l h B, h + 1, copy - 1))
                (loopZ (copy - 1) (lrstep B) (arr_set l h B, h + 1, copy - 1))) by (destruct G as [_ G]; exact G).
  apply loopZ_lock.
  - split; [reflexivity|]. cbn [RINV]. split; [lia|]. split; [lia|]. split; [lia|]. split; [rewrite arr_len_set; exact HL|].
    split; [exact HF|]. intros i Hi. rewrite arr_get_set. unfold arr_inb. rewrite HL.
    destruct (Z.eqb_spec h i) as [<-|NE]; cbn [andb].
    + replace ((0 <=? h) && (h <? 320)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia). lia.
    + apply HR. lia.
  - intros a3 a4 [<- INV]. split; [reflexivity|]. split; [reflexivity|].
    destruct a3 as [[l3 h3] c3]. cbn [RINV] in INV. destruct INV as (I1 & I2 & I3 & I4 & I5 & I6).
    cbn [lrstep]. destruct (Z.eqb_spec c3 0) as [Z0|NZ]; cbn [negb snd RINV].
    + exact (conj I1 (conj I2 (conj I3 (conj I4 (conj I5 I6))))).
    + rewrite (wrap32_id (h3 + 1)) by lia. rewrite (wrap32_id (c3 - 1)) by lia. rewrite (wrap16_id B) by lia.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [rewrite arr_len_set; exact I4|]. split; [exact I5|].
      intros i Hi. rewrite arr_get_set. unfold arr_inb. rewrite I4.
      destruct (Z.eqb_spec h3 i) as [<-|NE]; cbn [andb].
      * replace ((0 <=? h3) && (h3 <? 320)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia). lia.
      * apply I6. lia.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** CODELENS's body *)
(* ------------------------------------------------------------------------ *)

(** the monad, without unfolding the state's projections and setters *)
Ltac wred2 := cbv beta iota zeta delta [abind aret gs gr us ur uc aleave set_mode set_msg go_bad BITS HOLD DROPBITS
                                        DECODE1 DECODE2 set_lens w_s w_c w_r wset_s wset_r wset_c
       ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
       irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret].

(** carry LREL / RINV across the destructed loop results by conversion (rewrite misses the goal's copies) *)
Lemma LREL_eq : forall a b x y, LREL a b -> a = x -> b = y -> LREL x y.
Proof. intros a b x y H <- <-; exact H. Qed.
Lemma RINV_eq : forall h c a x, RINV h c a -> a = x -> RINV h c x.
Proof. intros h c a x H <-; exact H. Qed.

Lemma pj_have_lens : forall s l, is_have (iset_lens s l) = is_have s. Proof. intros [] l; reflexivity. Qed.
Lemma pj_have_have : forall s h, is_have (iset_have s h) = h. Proof. intros [] h; reflexivity. Qed.
Lemma pj_lens_lens : forall s l, is_lens (iset_lens s l) = l. Proof. intros [] l; reflexivity. Qed.
Lemma pj_wa_lens : forall s L W C, is_lens (wa s L W C) = L. Proof. intros [] L W C; reflexivity. Qed.
Lemma pj_wa_have : forall s L W C, is_have (wa s L W C) = is_have s. Proof. intros [] L W C; reflexivity. Qed.
Lemma pj_wa_nlen : forall s L W C, is_nlen (wa s L W C) = is_nlen s. Proof. intros [] L W C; reflexivity. Qed.
Lemma pj_wa_ndist : forall s L W C, is_ndist (wa s L W C) = is_ndist s. Proof. intros [] L W C; reflexivity. Qed.
Lemma pj_wa_lenbits : forall s L W C, is_lenbits (wa s L W C) = is_lenbits s. Proof. intros [] L W C; reflexivity. Qed.
Lemma pj_wa_lencode : forall s L W C, is_lencode (wa s L W C) = is_lencode s. Proof. intros [] L W C; reflexivity. Qed.
Lemma pj_wa_mode : forall s L W C, is_mode (wa s L W C) = is_mode s. Proof. intros [] L W C; reflexivity. Qed.

Ltac pj := rewrite ?pj_have_lens, ?pj_lens_lens, ?pj_wa_lens, ?pj_wa_have, ?pj_wa_nlen, ?pj_wa_ndist, ?pj_wa_lenbits,
                   ?pj_wa_lencode, ?pj_wa_mode.

Lemma iset_lens_wa : forall s L W C l, iset_lens (wa s L W C) l = wa s l W C. Proof. intros [] L W C l; reflexivity. Qed.
Lemma iset_have_wa : forall s L W C h, iset_have (wa s L W C) h = wa (iset_have s h) L W C. Proof. intros [] L W C h; reflexivity. Qed.

(** [CLR] after a write of lens and [have] only *)
Lemma CLR_lens : forall s1 L W C c r l1 l2 h' c' r',
  CLR (mkW s1 c r) (mkW (wa s1 L W C) c r) ->
  arr_len l1 = 320 -> arr_len l2 = 320 -> 0 <= h' ->
  (forall i, 0 <= i -> (i < 19 \/ i < h') -> arr_get l2 i = arr_get l1 i) ->
  (forall i, 0 <= i < h' -> 0 <= arr_get l1 i <= 15) ->
  CLR (mkW (iset_have (iset_lens s1 l1) h') c' r') (mkW (iset_have (iset_lens (wa s1 L W C) l2) h') c' r').
Proof.
  intros s1 L W C c r l1 l2 h' c' r' CL A1 A2 H0 AG RG.
  destruct CL as (_ & (Al1 & Aw1 & Ac1) & (Al2 & Aw2 & Ac2) & HM & HLC & TVC & CAG0 & _ & HNL & HND & _ & _).
  cbn [w_s] in *. unfold CLR, WK, AL3, CAG in *. destruct s1. cbn in *.
  split; [split; [reflexivity|]; split; [reflexivity| reflexivity]|].
  split; [split; [exact A1|]; split; [exact Aw1 | exact Ac1]|].
  split; [split; [exact A2|]; split; [exact Aw2 | exact Ac2]|].
  split; [exact HM|]. split; [exact HLC|]. split; [exact TVC|]. split; [exact CAG0|]. split; [exact H0|]. split; [exact HNL|]. split; [exact HND|]. split; [exact AG | exact RG].
Qed.

(** [BADR] after a [go_bad] (mode BAD, arrays as they were) *)
Lemma BADR_bad : forall s1 L W C c' r',
  AL3 s1 -> AL3 (wa s1 L W C) ->
  BADR (mkW (iset_mode s1 BAD) c' r') (mkW (iset_mode (wa s1 L W C) BAD) c' r').
Proof.
  intros s1 L W C c' r' (A1 & Aw1 & Ac1) (A2 & Aw2 & Ac2). unfold BADR, WK, AL3 in *. destruct s1. cbn in *.
  split; [split; [reflexivity|]; split; [reflexivity| reflexivity]|].
  split; [split; [exact A1|]; split; [exact Aw1 | exact Ac1]|].
  split; [split; [exact A2|]; split; [exact Aw2 | exact Ac2]|]. reflexivity.
Qed.

(** the repeat's common tail: the "too many" check, then the repeat itself *)
Ltac rep_tail s1 L W C c r CL0 AL1 AL2 Al1 Al2 H0 HLT LAG LRG Bv :=
  match goal with |- context [if ?nl + ?nd <? ?hv + ?cp then _ else _] =>
    destruct (Z.ltb_spec (nl + nd) (hv + cp)) as [OV|OK]; wred2; pj;
    [ cbn [RRb]; split; [reflexivity|]; exact (BADR_bad _ L W C _ _ AL1 AL2) |];
    rewrite !lens_repeat_eq; wred2; pj;
    let EL1 := fresh "EL1" in let EL2 := fresh "EL2" in
    pose proof (lens_repeat_rel cp Bv (is_lens s1) L hv ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Al1
                  (fun i Hi Hi' => LAG i Hi Hi')) as RL;
    pose proof (lrepeat_inv cp Bv (is_lens s1) hv ltac:(lia) Al1 ltac:(lia) ltac:(lia) ltac:(lia) LRG) as RI;
    destruct (loopZ cp (lrstep Bv) (is_lens s1, hv, cp)) as [[l1' h1'] c1'] eqn:EL1;
    destruct (loopZ cp (lrstep Bv) (L, hv, cp)) as [[l2' h2'] c2'] eqn:EL2;
    let RL' := fresh "RL'" in let RI' := fresh "RI'" in
    pose proof (LREL_eq _ _ _ _ RL EL1 EL2) as RL'; pose proof (RINV_eq _ _ _ _ RI EL1) as RI'; clear RL RI;
    cbn [LREL] in RL'; cbn [RINV] in RI';
    destruct RL' as (-> & -> & ALR & _ & _ & _ & AL320 & AGR);
    destruct RI' as (RI1 & RI2 & RI3 & RI4 & RI5 & RI6);
    cbn [RRb]; split; [reflexivity|]; split;
    [ apply (CLR_lens s1 L W C c r l1' l2' h1' _ _ CL0); [exact RI4 | lia | lia | exact AGR | exact RI6]
    | cbn [w_s]; rewrite pj_have_have; lia ]
  end.

Lemma codelens_body_rel : forall s1 L W C c r,
  CLR (mkW s1 c r) (mkW (wa s1 L W C) c r) -> is_have s1 < is_nlen s1 + is_ndist s1 ->
  RRb (fun (ok : bool) w1 w2 => if ok then CLR w1 w2 /\ is_have s1 < is_have (w_s w1) else BADR w1 w2)
      (codelens_body (mkW s1 c r)) (codelens_body (mkW (wa s1 L W C) c r)).
Proof.
  intros s1 L W C c r CL0 HLT. pose proof CL0 as CL.
  destruct CL as (_ & AL1 & AL2 & HM & HLC & TVC & CAG0 & H0 & HNL & HND & LAG & LRG). cbn [w_s] in *.
  pose proof AL1 as (Al1 & _ & _). pose proof AL2 as (Al2' & _ & _). rewrite pj_wa_lens in Al2'.
  rewrite pj_wa_lens in LAG.
  assert (TVC' : TV CODES (is_codes s1) (is_next s1) (is_lencode s1) (is_lenbits s1)) by (rewrite HLC; exact TVC).
  pose proof (root_rd s1 L W C CODES (is_lencode s1) (is_lenbits s1) (or_introl eq_refl) TVC' (fun _ => CAG0)) as HR.
  unfold codelens_body. wred2. pj.
  dc3 ltac:(exact HR); wred2; pj; [| wk_close | wk_close].
  destruct (Z.ltb_spec (code_val here) 16) as [V16|V16]; wred2; pj.
  { pose proof (code_val_bound here) as CVB.
    cbn [RRb]. split; [reflexivity|]. split.
    - apply (CLR_lens s1 L W C c r _ _ _ _ _ CL0); [rewrite arr_len_set; exact Al1 | rewrite arr_len_set; exact Al2' | |
                                                   | ].
      + rewrite wrap32_id by lia. lia.
      + rewrite wrap32_id by lia. intros i Hi Hi'. rewrite !arr_get_set. unfold arr_inb. rewrite Al1, Al2'.
        destruct (Z.eqb_spec (is_have s1) i) as [<-|NE]; cbn [andb]; [replace ((0 <=? is_have s1) && (is_have s1 <? 320)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia); reflexivity|]. apply LAG; lia.
      + rewrite wrap32_id by lia. intros i Hi. rewrite arr_get_set. unfold arr_inb. rewrite Al1.
        destruct (Z.eqb_spec (is_have s1) i) as [<-|NE]; cbn [andb].
        * replace ((0 <=? is_have s1) && (is_have s1 <? 320)) with true
            by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
          rewrite wrap16_id by lia. lia.
        * apply LRG. lia.
    - cbn [w_s]. rewrite pj_have_have. rewrite wrap32_id by lia. lia. }
  destruct (code_val here =? 16) eqn:E16; wred2; pj.
  { nb3; wred2; pj; [| wk_close | wk_close].
    destruct (Z.eqb_spec (is_have s1) 0) as [Z0|NZ]; wred2; pj.
    { cbn [RRb]. split; [reflexivity|]. exact (BADR_bad _ L W C _ _ AL1 AL2). }
    rewrite (LAG (is_have s1 - 1)) by lia.
    pose proof (LRG (is_have s1 - 1) ltac:(lia)) as RB.
    match goal with |- context [BITSv ?h 2] => pose proof (BITSv_root h 2 ltac:(lia)) as B2; change (2 ^ 2) with 4 in B2 end.
    rep_tail s1 L W C c r CL0 AL1 AL2 Al1 Al2' H0 HLT LAG LRG (arr_get (is_lens s1) (is_have s1 - 1)). }
  destruct (code_val here =? 17) eqn:E17; wred2; pj.
  { nb3; wred2; pj; [| wk_close | wk_close].
    match goal with |- context [BITSv ?h 3] => pose proof (BITSv_root h 3 ltac:(lia)) as B3; change (2 ^ 3) with 8 in B3 end.
    rep_tail s1 L W C c r CL0 AL1 AL2 Al1 Al2' H0 HLT LAG LRG 0. }
  nb3; wred2; pj; [| wk_close | wk_close].
  match goal with |- context [BITSv ?h 7] => pose proof (BITSv_root h 7 ltac:(lia)) as B7; change (2 ^ 7) with 128 in B7 end.
  rep_tail s1 L W C c r CL0 AL1 AL2 Al1 Al2' H0 HLT LAG LRG 0.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** TABLE's last helper: the literal / length and distance tables *)
(* ------------------------------------------------------------------------ *)

(** the relation at a step boundary, on the records: [WK], the lengths, and LEN's tables when the mode is LEN *)
Definition TQ (w1 w2 : iw) : Prop :=
  WK w1 w2 /\ AL3 (w_s w1) /\ AL3 (w_s w2) /\ (is_mode (w_s w1) = LEN -> LV (w_s w1) (w_s w2)).

(** close an [RRb TQ] goal on two literal records whose mode is not LEN *)
Ltac tq_close :=
  cbn [RRb]; split; [reflexivity|]; unfold TQ, WK, AL3, wa;
  cbn [w_s w_c w_r is_mode is_lens is_work is_codes iset_codes iset_work iset_lens];
  split; [split; [reflexivity|]; split; reflexivity|];
  split; [split; [|split]; lia|];
  split; [split; [|split]; lia|];
  intros X; unfold BAD, LEN in X; discriminate X.

Lemma back_tables_am_rel : forall s1 L W C c r,
  (CLR (mkW s1 c r) (mkW (wa s1 L W C) c r) /\ is_nlen s1 + is_ndist s1 <= is_have s1) \/
  BADR (mkW s1 c r) (mkW (wa s1 L W C) c r) ->
  RRb (fun (_ : unit) w1 w2 => TQ w1 w2) (back_tables_am (mkW s1 c r)) (back_tables_am (mkW (wa s1 L W C) c r)).
Proof.
  intros s1 L W C c r [[CL HV] | BD].
  2:{ destruct BD as (_ & AL1 & AL2 & HM). cbn [w_s] in AL1, AL2, HM.
      unfold back_tables_am. wred2. rewrite pj_wa_mode, HM, Z.eqb_refl. cbv beta iota.
      cbn [RRb]. split; [reflexivity|]. unfold TQ. cbn [w_s].
      split; [apply WK_wa|]. split; [exact AL1|]. split; [exact AL2|].
      intros X. rewrite HM in X. unfold BAD, LEN in X. discriminate X. }
  destruct CL as (_ & (Al1 & Aw1 & Ac1) & (Al2 & Aw2 & Ac2) & HM & _ & _ & _ & H0 & HNL & HND & LAG & LRG).
  dst s1. unfold wa in *.
  cbn [w_s is_lens is_work is_codes is_have is_mode is_nlen is_ndist iset_codes iset_work iset_lens] in *. subst f_mode.
  unfold back_tables_am. wred. change (TABLE =? BAD) with false. cbv beta iota.
  rewrite (LAG 256) by lia.
  destruct (Z.eqb_spec (arr_get f_lens 256) 0) as [E256|E256]; wred; [tq_close|].
  (* the literal/length table, both runs *)
  assert (pN : 0 <= f_nlen <= 288) by lia.
  assert (pAg : forall s, 0 <= s < f_nlen -> arr_get f_lens (0 + s) = arr_get L (0 + s)).
  { intros s Hs. symmetry. apply LAG; lia. }
  assert (pLv : forall s, 0 <= s < f_nlen -> 0 <= arr_get f_lens (0 + s) <= 15).
  { intros s Hs. rewrite Z.add_0_l. apply LRG. lia. }
  assert (pC : LENS = CODES -> f_nlen <= 19 /\ 9 = 7 /\ (forall s, 0 <= s < f_nlen -> arr_get f_lens (0 + s) <= 7))
    by (intros X; discriminate X).
  assert (pD : LENS = DISTS -> f_nlen <= 32) by (intros X; discriminate X).
  assert (pB : 1 <= 9 <= 15) by lia.
  assert (p0 : 0 <= 0) by lia.
  assert (pR : 0 + it_room LENS <= arr_len f_codes) by (cbn [it_room]; unfold ENOUGH_LENS; lia).
  assert (pR2 : 0 + it_room LENS <= arr_len C) by (cbn [it_room]; unfold ENOUGH_LENS; lia).
  assert (pW : f_nlen <= arr_len f_work) by lia.
  assert (pW2 : f_nlen <= arr_len W) by lia.
  pose proof (inflate_table_rel LENS f_lens L 0 f_nlen f_codes C 0 9 f_work W pN pAg pLv pC pD pB p0 pR pR2 pW pW2) as R1.
  pose proof (inflate_table_lengths LENS f_lens 0 f_nlen f_codes 0 9 f_work) as LEN1. cbv zeta in LEN1.
  pose proof (inflate_table_lengths LENS L 0 f_nlen C 0 9 W) as LEN1'. cbv zeta in LEN1'.
  pose proof (inflate_table_fail_shape LENS f_lens 0 f_nlen f_codes 0 9 f_work) as FL1. cbv zeta in FL1.
  pose proof (inflate_table_fail_shape LENS L 0 f_nlen C 0 9 W) as FL1'. cbv zeta in FL1'.
  pose proof (tab_ok_of_shape LENS f_lens 0 f_nlen f_codes 0 9 f_work pN pLv pC pD pB p0 pR pW) as TS1.
  clear pAg pC pD pB pR pR2 pW pW2.
  destruct (inflate_table LENS f_lens 0 f_nlen f_codes 0 9 f_work) as [[[[ret1 tbl1] nx1] lb1] wk1] eqn:IT1.
  destruct (inflate_table LENS L 0 f_nlen C 0 9 W) as [[[[ret2 tbl2] nx2] lb2] wk2] eqn:IT2.
  cbn [fst snd] in R1, LEN1, LEN1', FL1, FL1', TS1. destruct R1 as [<- R1].
  destruct LEN1 as [LT1 LW1]. destruct LEN1' as [LT1' LW1'].
  wred. destruct (Z.eqb_spec ret1 0) as [R0|R0]; wred.
  2:{ destruct (FL1 R0) as [-> ->]. destruct (FL1' R0) as [-> ->]. tq_close. }
  destruct (R1 R0) as (<- & <- & Hlb & _ & Hnx & AG1 & OUT1).
  destruct (TS1 R0) as (TL1 & BL1 & NX1 & _ & _). cbn [it_room] in NX1, Hnx. unfold ENOUGH_LENS in NX1, Hnx.
  (* the distance table, both runs *)
  assert (qN : 0 <= f_ndist <= 288) by lia.
  assert (qAg : forall s, 0 <= s < f_ndist -> arr_get f_lens (f_nlen + s) = arr_get L (f_nlen + s)).
  { intros s Hs. symmetry. apply LAG; lia. }
  assert (qLv : forall s, 0 <= s < f_ndist -> 0 <= arr_get f_lens (f_nlen + s) <= 15).
  { intros s Hs. apply LRG. lia. }
  assert (qC : DISTS = CODES -> f_ndist <= 19 /\ 6 = 7 /\ (forall s, 0 <= s < f_ndist -> arr_get f_lens (f_nlen + s) <= 7))
    by (intros X; discriminate X).
  assert (qD : DISTS = DISTS -> f_ndist <= 32) by (intros _; lia).
  assert (qB : 1 <= 6 <= 15) by lia.
  assert (q0 : 0 <= nx1) by lia.
  assert (qR : nx1 + it_room DISTS <= arr_len tbl1) by (cbn [it_room]; unfold ENOUGH_DISTS; lia).
  assert (qR2 : nx1 + it_room DISTS <= arr_len tbl2) by (cbn [it_room]; unfold ENOUGH_DISTS; lia).
  assert (qW : f_ndist <= arr_len wk1) by lia.
  assert (qW2 : f_ndist <= arr_len wk2) by lia.
  pose proof (inflate_table_rel DISTS f_lens L f_nlen f_ndist tbl1 tbl2 nx1 6 wk1 wk2 qN qAg qLv qC qD qB q0 qR qR2 qW qW2)
    as R2.
  pose proof (inflate_table_lengths DISTS f_lens f_nlen f_ndist tbl1 nx1 6 wk1) as LEN2. cbv zeta in LEN2.
  pose proof (inflate_table_lengths DISTS L f_nlen f_ndist tbl2 nx1 6 wk2) as LEN2'. cbv zeta in LEN2'.
  pose proof (inflate_table_fail_shape DISTS f_lens f_nlen f_ndist tbl1 nx1 6 wk1) as FL2. cbv zeta in FL2.
  pose proof (inflate_table_fail_shape DISTS L f_nlen f_ndist tbl2 nx1 6 wk2) as FL2'. cbv zeta in FL2'.
  pose proof (tab_ok_of_shape DISTS f_lens f_nlen f_ndist tbl1 nx1 6 wk1 qN qLv qC qD qB q0 qR qW) as TS2.
  clear qAg qC qD qB qR qR2 qW qW2.
  destruct (inflate_table DISTS f_lens f_nlen f_ndist tbl1 nx1 6 wk1) as [[[[rd1 tb1] ny1] db1] wl1] eqn:IT3.
  destruct (inflate_table DISTS L f_nlen f_ndist tbl2 nx1 6 wk2) as [[[[rd2 tb2] ny2] db2] wl2] eqn:IT4.
  cbn [fst snd] in R2, LEN2, LEN2', FL2, FL2', TS2. destruct R2 as [<- R2].
  destruct LEN2 as [LT2 LW2]. destruct LEN2' as [LT2' LW2'].
  wred. destruct (Z.eqb_spec rd1 0) as [Q0|Q0]; wred.
  2:{ destruct (FL2 Q0) as [-> ->]. destruct (FL2' Q0) as [-> ->]. tq_close. }
  destruct (R2 Q0) as (<- & <- & Hdb & _ & Hny & AG2 & OUT2).
  destruct (TS2 Q0) as (TD2 & BD2 & NX2 & _ & _). cbn [it_room] in NX2, Hny. unfold ENOUGH_DISTS in NX2, Hny.
  (* the two tables agree below the new extent; the first run's are valid *)
  assert (AG : forall i, 0 <= i < ny1 -> arr_get tb2 i = arr_get tb1 i).
  { intros i Hi. destruct (Z_lt_le_dec i nx1) as [Hl|Hl].
    - assert (Ho : ~ (nx1 <= i < ny1)) by lia. destruct (OUT2 i Ho) as [-> ->]. symmetry. apply AG1. lia.
    - symmetry. apply AG2. lia. }
  assert (TL2 : tab_ok LENS (cat tb1 (CDyn 0)) lb1 nx1 = true).
  { apply (tab_ok_ext LENS (cat tbl1 (CDyn 0))). 2:{ replace nx1 with (nx1 - 0) by lia. exact TL1. }
    intros i Hi. cbn [cat]. Transparent cat. unfold cat. refine (proj1 (OUT2 _ _)). lia. }
  cbn [RRb]. split; [reflexivity|]. unfold TQ, WK, AL3, wa.
  cbn [w_s w_c w_r is_mode is_lens is_work is_codes iset_codes iset_work iset_lens].
  split; [split; [reflexivity|]; split; reflexivity|].
  split; [split; [|split]; lia|].
  split; [split; [|split]; lia|].
  intros _. unfold LV, TVL, TVD, TV, dyn, CAG.
  cbn [is_codes is_next is_lencode is_lenbits is_distcode is_distbits].
  split; [exists nx1; split; [lia|]; split; [lia | exact TL2]|].
  split; [exists (ny1 - nx1); split; [lia|]; split; [lia | exact TD2]|].
  intros _ i Hi. apply AG. lia.
Qed.

