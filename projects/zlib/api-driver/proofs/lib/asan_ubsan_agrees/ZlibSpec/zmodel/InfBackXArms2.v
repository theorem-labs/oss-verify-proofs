(** * spec/zmodel/InfBackXArms2 — BK_EXTRA / BK_OUT: STORED, TABLE and LEN, and one step (g-residue,           )

    InfBackXArms's [BQ] through each arm, as InfBackFuelArms did [FI]: the helpers lifted by [liftQ], PULL by [PULLQ],
    ROOM by [ROOMQ], the record steps by [BQ_mod] with InfBackXArms's [XR_*]; CODELENS's loop by its fuel index.
    [back_step_xo]: from [bk_finv] and [bk_xinv], a BOk keeps [GS] (so [bk_xinv]) and a BOut leaves [bk_oinv]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvKit
  InflateInvTbl InfBack InfBackClinv InfBackMu InfBackX InfBackO InfBackFuelFast InfBackFuelFastB InfBackFuelBM
  InfBackFuelOps InfBackFuelRun InfBackFuelHelp InfBackFuelLen InfBackFuelTab InfBackFuelTab2 InfBackFuelArms
  InfBackFuelInst InfBackXAm InfBackXAll InfBackXTrip InfBackXFast InfBackXHelp InfBackXArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Ltac xmode := unfold TYPE, STORED, TABLE, LEN, DONE, BAD; lia.

Lemma STOREDQ : forall b : bstZ, GS b -> is_mode (w_s (b_w b)) = STORED ->
  BQ (fun _ _ => True) (back_STORED ZArmsGen.ib_in ZArmsGen.ib_out b).
Proof.
  intros b G HM. unfold back_STORED.
  apply (BQ_bind _ _ (fun ok b' => (ok = true -> is_mode (w_s (b_w b')) = STORED /\ 0 <= is_length (w_s (b_w b')) <= 65535)
                                   /\ (ok = false -> is_mode (w_s (b_w b')) = BAD))).
  - apply (liftQ back_stored_am (fun w => is_mode (w_s w) = STORED)
             (fun _ ok w' => (ok = true -> is_mode (w_s w') = STORED /\ 0 <= is_length (w_s w') <= 65535)
                             /\ (ok = false -> is_mode (w_s w') = BAD)) 64 b); [| | apply stored_nr | exact G | exact HM].
    + intros w Iw Xw Qw. eapply hpost_mono; [exact (stored_q w Iw Xw Qw)|]. intros x w' (A1 & A2 & A3 & A4 & A5).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3 | split; [exact A4 | exact A5]].
    + intros [s c r]. apply stored_af.
  - intros ok b1 G1 (P1 & P2). destruct ok; [| apply BQ_ret; [exact G1 | exact I]].
    destruct (P1 eq_refl) as (M1 & L1).
    set (J := fun b2 : bstZ => is_mode (w_s (b_w b2)) = STORED /\ 0 <= is_length (w_s (b_w b2)) < 2 ^ 31).
    unfold bseq. apply (BQ_bind _ _ (fun _ b2 => J b2)).
    + apply bwhileQ; [unfold J; split; [exact M1 | change (2 ^ 31) with 2147483648; lia] | exact G1 |].
      intros b2 J2 G2 _. pose proof J2 as (M2 & L2).
      apply (BQ_bind _ _ (fun _ b3 => b3 = b2)); [apply PULLQ; exact G2|].
      intros [] b3 G3 E3. subst b3.
      apply (BQ_bind _ _ (fun _ b4 => is_mode (w_s (b_w b4)) = is_mode (w_s (b_w b2))
                                       /\ is_length (w_s (b_w b4)) = is_length (w_s (b_w b2))
                                       /\ 1 <= ir_left (w_r (b_w b4)))); [apply ROOMQ; exact G3|].
      intros [] b4 G4 (M4 & L4 & _). rewrite M2 in M4. rewrite <- L4 in L2.
      pose proof G4 as ((Fw & _) & X4 & _).
      destruct (IW_stored_copy (b_w b4) Fw L2) as (S1 & S2 & S3 & S4 & S5).
      apply BQ_mod; [exact G4 | exact S1 | exact S2 | exact (XR_stored_copy _ Fw X4 ltac:(lia)) |].
      unfold J. cbn [b_w bset_w]. rewrite S4, M4. split; [reflexivity | exact S5].
    + intros [] b2 G2 J2. pose proof J2 as (M2 & L2). pose proof G2 as ((Fw & _) & X2 & _).
      destruct (IW_setTYPE (b_w b2) Fw ltac:(rewrite M2; xmode) ltac:(rewrite M2; xmode)) as (T1 & T2 & T3).
      apply BQ_mod; [exact G2 | exact T1 | lia | exact (XR_setTYPE _ X2 ltac:(rewrite M2; xmode)) | exact I].
Qed.

Lemma codelens_loopQ : forall b : bstZ, GS b -> bk_clinv (w_s (b_w b)) -> is_mode (w_s (b_w b)) = TABLE ->
  is_have (w_s (b_w b)) = 0 -> BQ (fun _ b' => CLQw (b_w b')) (back_codelens ZArmsGen.ib_in b).
Proof.
  intros b G CL HM H0. unfold back_codelens.
  apply (iterZ_inv_idx (fun k b1 => GS b1 /\ bk_clinv (w_s (b_w b1)) /\ is_mode (w_s (b_w b1)) = TABLE
                                    /\ 316 - is_have (w_s (b_w b1)) < k)
                       (fun r => BQ (fun _ b' => CLQw (b_w b')) r)).
  - split; [exact G|]. split; [exact CL|]. split; [exact HM | lia].
  - intros k b1 Hk (G1 & C1 & T1 & K1). cbv beta zeta.
    destruct (Z.ltb_spec (is_have (w_s (b_w b1))) (is_nlen (w_s (b_w b1)) + is_ndist (w_s (b_w b1)))) as [LT|GE].
    + pose proof (liftQ codelens_body
         (fun w => is_mode (w_s w) = TABLE /\ bk_clinv (w_s w) /\ is_have (w_s w) < is_nlen (w_s w) + is_ndist (w_s w))
         (fun s0 ok w' => bk_clinv (w_s w') /\ (is_mode (w_s w') = TABLE \/ is_mode (w_s w') = BAD)
                          /\ (ok = true -> is_mode (w_s w') = TABLE /\ is_have s0 + 1 <= is_have (w_s w'))
                          /\ (ok = false -> is_mode (w_s w') = BAD)) 64 b1) as LF.
      specialize (LF ltac:(intros w Iw Xw (Ta & Ca & La); eapply hpost_mono; [exact (codelens_q w Iw Xw Ta Ca La)|];
                           intros x w' (A1 & A2 & A3 & A4 & A5 & A6 & A7);
                           split; [exact A1|]; split; [exact A2|]; split; [exact A3|];
                           split; [exact A4|]; split; [exact A5|]; split; [exact A6 | exact A7])
                     ltac:(intros [s c r]; apply codelens_af) codelens_nr G1 (conj T1 (conj C1 LT))).
      unfold lift. destruct (lift_k ZArmsGen.ib_in 64 codelens_body b1) as [[|] b2|b2]; cbn [BQ] in LF |- *.
      * destruct LF as (G2 & C2 & D2 & E2 & _). destruct (E2 eq_refl) as (T2 & H2).
        split; [exact G2|]. split; [exact C2|]. split; [exact T2 | lia].
      * destruct LF as (G2 & C2 & D2 & _ & E2). split; [exact G2|].
        unfold CLQw. split; [exact C2|]. rewrite (E2 eq_refl).
        split; [right; reflexivity | intros X; unfold BAD, TABLE in X; lia].
      * exact LF.
    + cbn [BQ]. split; [exact G1|]. unfold CLQw. split; [exact C1|]. split; [left; exact T1 | intros _; lia].
  - intros k b1 Hk (G1 & C1 & T1 & K1). cbn [BQ]. split; [exact G1|].
    unfold CLQw. split; [exact C1|]. split; [left; exact T1|]. intros _.
    destruct C1 as (HNL & HND & HH & _). lia.
Qed.

Lemma TABLEQ : forall b : bstZ, GS b -> is_mode (w_s (b_w b)) = TABLE -> BQ (fun _ _ => True) (back_TABLE ZArmsGen.ib_in b).
Proof.
  intros b G HM. unfold back_TABLE.
  apply (BQ_bind _ _ (fun ok b' => ok = true -> bk_clinv (w_s (b_w b')) /\ is_mode (w_s (b_w b')) = TABLE
                                                /\ is_have (w_s (b_w b')) = 0)).
  - apply (liftQ back_table_am (fun w => is_mode (w_s w) = TABLE)
             (fun _ ok w' => ok = true -> bk_clinv (w_s w') /\ is_mode (w_s w') = TABLE /\ is_have (w_s w') = 0) 64 b);
      [| | apply table_nr | exact G | exact HM].
    + intros w Iw Xw Qw. eapply hpost_mono; [exact (table_q w Iw Xw Qw)|]. intros x w' (A1 & A2 & A3 & A4).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3 | exact A4].
    + intros [s c r]. apply table_af.
  - intros ok b1 G1 P1. destruct ok; [| apply BQ_ret; [exact G1 | exact I]].
    destruct (P1 eq_refl) as (C1 & T1 & H1). unfold bseq.
    apply (BQ_bind _ _ (fun _ b2 => CLQw (b_w b2))); [apply codelens_loopQ; assumption |].
    intros [] b2 G2 Q2.
    pose proof (liftQ back_tables_am CLQw (fun _ _ _ => True) 64 b2) as LT.
    specialize (LT ltac:(intros w Iw Xw (C & M & V); eapply hpost_mono; [exact (tables_q w Iw Xw C M V)|];
                         intros x w' (A1 & A2 & A3); split; [exact A1|]; split; [exact A2|]; split; [exact A3 | exact I])
                   ltac:(intros [s c r]; apply tables_af) tables_nr G2 Q2).
    unfold lift. exact LT.
Qed.

Definition LJ (b : bstZ) : Prop := is_mode (w_s (b_w b)) = LEN /\ 0 <= is_length (w_s (b_w b)) < 2 ^ 31.

Lemma tripQ : forall b : bstZ, LJ b -> GS b ->
  BQ (fun _ b' => LJ b') (bseq (ROOM ZArmsGen.ib_out) (bmod match_copy_trip) b).
Proof.
  intros b J3 G3. pose proof J3 as (M3 & L3). unfold bseq.
  apply (BQ_bind _ _ (fun _ b4 => is_mode (w_s (b_w b4)) = is_mode (w_s (b_w b))
                                   /\ is_length (w_s (b_w b4)) = is_length (w_s (b_w b)) /\ 1 <= ir_left (w_r (b_w b4))));
    [apply ROOMQ; exact G3|].
  intros [] b4 G4 (M4 & L4 & _). rewrite M3 in M4. rewrite <- L4 in L3.
  pose proof G4 as ((Fw & _) & X4 & _).
  destruct (IW_match_copy_trip (b_w b4) Fw L3) as (S1 & S2 & S3 & S4 & S5).
  apply BQ_mod; [exact G4 | exact S1 | lia | exact (XR_match_copy_trip _ X4) |].
  unfold LJ. cbn [b_w bset_w]. rewrite S4, M4. split; [reflexivity | exact S5].
Qed.

Lemma LENQ : forall b : bstZ, GS b -> is_mode (w_s (b_w b)) = LEN ->
  BQ (fun _ _ => True) (back_LEN ZArmsGen.ib_in ZArmsGen.ib_out b).
Proof.
  intros b G HM. pose proof G as ((Fw0 & _) & Xw0 & _).
  unfold back_LEN. rewrite bbind_bgets. cbv beta.
  destruct ((6 <=? ir_have (w_r (b_w b))) && (258 <=? ir_left (w_r (b_w b)))) eqn:FC.
  { apply andb_prop in FC as [F6 F258]. apply Z.leb_le in F6. apply Z.leb_le in F258.
    destruct (IW_back_fast (b_w b) Fw0 HM F6 F258) as (A1 & A2 & A3).
    apply BQ_mod; [exact G | exact A1 | exact A2 | exact (XR_back_fast _ Fw0 Xw0 HM F6 F258) | exact I]. }
  apply (BQ_bind _ _ (fun _ b1 => is_mode (w_s (b_w b1)) = LEN /\ 0 <= is_length (w_s (b_w b1)) < 2 ^ 16)).
  { apply (liftQ back_lsym_am (fun w => is_mode (w_s w) = LEN)
             (fun _ _ w' => is_mode (w_s w') = LEN /\ 0 <= is_length (w_s w') < 2 ^ 16) 64 b); [| | apply lsym_nr | exact G | exact HM].
    - intros w Iw Xw Qw. eapply hpost_mono; [exact (lsym_q w Iw Xw Qw)|]. intros x w' (A1 & A2 & A3 & A4 & A5).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3 | split; [exact A4 | exact A5]].
    - intros [s c r]. apply lsym_af. }
  intros here b1 G1 (M1 & L1). cbv beta zeta. pose proof G1 as ((Fw1 & _) & X1 & _).
  destruct (code_op here =? 0).
  { apply (BQ_bind _ _ (fun _ b2 => 1 <= ir_left (w_r (b_w b2)))).
    - pose proof (ROOMQ b1 G1) as R. destruct (ROOM ZArmsGen.ib_out b1) as [u b2|b2]; cbn [BQ] in R |- *; [| exact R].
      destruct R as (G2 & _ & _ & L2). split; [exact G2 | exact L2].
    - intros [] b2 G2 L2. rewrite bbind_bgets. cbv beta. pose proof G2 as ((Fw2 & _) & X2 & _).
      destruct (IW_put_byte (b_w b2) (is_length (w_s (b_w b2))) Fw2 L2) as (P1 & P2 & P3 & P4).
      apply BQ_mod; [exact G2 | exact P1 | lia | exact (XR_put_byte _ _ X2) | exact I]. }
  destruct (negb (Z.land (code_op here) 32 =? 0)).
  { destruct (IW_setTYPE (b_w b1) Fw1 ltac:(rewrite M1; xmode) ltac:(rewrite M1; xmode)) as (T1 & T2 & T3).
    apply BQ_mod; [exact G1 | exact T1 | lia | exact (XR_setTYPE _ X1 ltac:(rewrite M1; xmode)) | exact I]. }
  destruct (negb (Z.land (code_op here) 64 =? 0)).
  { pose proof (liftQ (go_bad MSG_invalid_literal_length_code) (fun w => is_mode (w_s w) = LEN) (fun _ _ _ => True)
                  64 b1) as LG.
    specialize (LG ltac:(intros w Iw Xw Qw; eapply hpost_mono;
                         [exact (go_bad_q _ w Iw Xw ltac:(rewrite Qw; xmode))|];
                         intros x w' (A1 & A2 & A3); split; [exact A1|]; split; [exact A2|]; split; [exact A3 | exact I])
                   ltac:(intros [s c r]; apply go_bad_af) (go_bad_nr _) G1 M1).
    unfold lift. exact LG. }
  apply (BQ_bind _ _ (fun ok b2 => ok = true -> LJ b2)).
  { apply (liftQ (back_dist_am (code_op here)) (fun w => is_mode (w_s w) = LEN /\ 0 <= is_length (w_s w) < 2 ^ 16)
             (fun _ ok w' => ok = true -> is_mode (w_s w') = LEN /\ 0 <= is_length (w_s w') < 2 ^ 31) 64 b1);
      [| | apply dist_nr | exact G1 | split; assumption].
    - intros w Iw Xw (Ma & Lb). eapply hpost_mono; [exact (dist_q _ w Iw Xw Ma Lb)|]. intros x w' (A1 & A2 & A3 & A4).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3 | exact A4].
    - intros [s c r]. apply dist_af. }
  intros ok b2 G2 P2. destruct ok; [| apply BQ_ret; [exact G2 | exact I]].
  unfold bseq at 1.
  apply (BQ_bind _ _ (fun _ b3 => LJ b3)); [apply tripQ; [exact (P2 eq_refl) | exact G2] |].
  intros [] b3 G3 J3.
  pose proof (bwhileQ 259 (fun w => negb (is_length (w_s w) =? 0)) (bseq (ROOM ZArmsGen.ib_out) (bmod match_copy_trip))
                LJ b3 J3 G3 ltac:(intros b4 J4 G4 _; apply tripQ; assumption)) as BW.
  destruct (bwhile 259 _ _ b3) as [u b5|b5]; cbn [BQ] in BW |- *; [| exact BW].
  destruct BW as (G5 & _). split; [exact G5 | exact I].
Qed.

(* ------------------------------------------------------------------------ *)
(** ** one step *)
(* ------------------------------------------------------------------------ *)

Theorem back_step_xo : forall b : bstZ, bk_finv b -> bk_xinv b ->
  BQ (fun _ _ => True) (back_step ZArmsGen.ib_in ZArmsGen.ib_out b).
Proof.
  intros b Hf Hx. pose proof (proj1 (bk_finv_FI b) Hf) as F.
  destruct Hx as (X1 & X2 & X3 & X4 & Z & O1 & O2 & O3 & X9 & X10 & X11 & X12 & O4).
  assert (XRb : XR (b_w b)).
  { unfold XR. split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [exact X4|].
    split; [exact X10|]. split; [exact X11 | exact X12]. }
  assert (XOb : XO (b_o b)) by (unfold XO; split; [exact O1|]; split; [exact O2|]; split; [exact O3 | exact O4]).
  assert (GSv : SV (b_i b) -> GS b).
  { intros S. unfold GS, FIZ. split; [exact F|]. split; [exact XRb|]. split; [exact Z|]. split; [exact XOb | exact S]. }
  unfold back_step. rewrite bbind_bgets. cbv beta.
  destruct (Z.eqb_spec (is_mode (w_s (b_w b))) TYPE) as [E|N1].
  { destruct X9 as [S | (_ & Hh & Hb & Hl)]; [exact (TYPEQ_SV b (GSv S) E)|].
    destruct b as [w [served bs] o]. cbn [b_w b_i b_o] in *.
    destruct served.
    - apply TYPEQ_SV; [| exact E]. apply GSv. reflexivity.
    - destruct bs as [|y ys].
      + apply TYPEQ_SV; [| exact E]. apply GSv. reflexivity.
      + apply (TYPEQ_first w (y :: ys) o F XRb Z XOb ltac:(discriminate) E Hh Hb Hl). }
  assert (S : SV (b_i b)) by (destruct X9 as [S | (E & _)]; [exact S | contradiction]).
  pose proof (GSv S) as G.
  destruct (Z.eqb_spec (is_mode (w_s (b_w b))) STORED) as [E|N2].
  { unfold bseq. apply (BQ_bind _ _ (fun _ _ => True)); [apply STOREDQ; assumption |].
    intros x b' G' _. apply BQ_ret; [exact G' | exact I]. }
  destruct (Z.eqb_spec (is_mode (w_s (b_w b))) TABLE) as [E|N3].
  { unfold bseq. apply (BQ_bind _ _ (fun _ _ => True)); [apply TABLEQ; assumption |].
    intros x b' G' _. apply BQ_ret; [exact G' | exact I]. }
  destruct (Z.eqb_spec (is_mode (w_s (b_w b))) LEN) as [E|N4].
  { unfold bseq. apply (BQ_bind _ _ (fun _ _ => True)); [apply LENQ; assumption |].
    intros x b' G' _. apply BQ_ret; [exact G' | exact I]. }
  destruct (is_mode (w_s (b_w b)) =? DONE); [apply BQ_leave; [exact G | rc_tac]|].
  destruct (is_mode (w_s (b_w b)) =? BAD); apply BQ_leave; [exact G | rc_tac | exact G | rc_tac].
Qed.

(** BK_EXTRA and BK_OUT,        's statements *)
Theorem back_step_xinv : back_step_xinv_stmt.
Proof.
  intros b b' x Hf Hx E. pose proof (back_step_xo b Hf Hx) as Q. rewrite E in Q. cbn [BQ] in Q.
  destruct Q as (G & _). exact (GS_xinv b' G).
Qed.

Theorem back_step_oinv : back_step_oinv_stmt.
Proof.
  intros b b' Hf Hx E. pose proof (back_step_xo b Hf Hx) as Q. rewrite E in Q. cbn [BQ] in Q. exact Q.
Qed.
