(** * spec/zmodel/InfBackFuelLen — LEN's slow path: the symbol and the distance (g-residue,           ;        's
    BK_FUEL)

    [lsym_fuel]: [back_lsym_am] keeps [IW] and lowers [muw] (the symbol uses at least one bit, [decsym_spec]);
    [dist_fuel]: [back_dist_am] keeps [IW] and does not raise [muw]; when it answers [true] the mode is LEN and the
    length is below [2 ^ 31] (the copy loop's premise).  [SAME]: the fields [IW] reads off the state, other than
    the tables' contents, unchanged. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvKit
  InflateInvRun InflateInvTab InflateInvDec InfBack InfBackArrs5 InfBackFuelRun InfBackFuelBM InfBackFuelOps
  InfBackFuelHelp InfBackFuelDec.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Definition SAME (s s' : inflate_state) : Prop :=
  is_mode s' = is_mode s /\ tabs s' = tabs s /\ is_sane s' = is_sane s /\ is_wsize s' = is_wsize s
  /\ is_whave s' = is_whave s /\ is_wnext s' = is_wnext s.

Lemma SAME_refl : forall s, SAME s s.
Proof. intros s. unfold SAME. repeat split; reflexivity. Qed.
Lemma SAME_trans : forall s1 s2 s3, SAME s1 s2 -> SAME s2 s3 -> SAME s1 s3.
Proof.
  intros s1 s2 s3 (A1 & A2 & A3 & A4 & A5 & A6) (B1 & B2 & B3 & B4 & B5 & B6). unfold SAME.
  rewrite B1, B2, B3, B4, B5, B6. repeat split; assumption.
Qed.
Lemma SAME_length : forall s v, SAME s (iset_length s v). Proof. intros s v. unfold SAME. repeat split; reflexivity. Qed.
Lemma SAME_offset : forall s v, SAME s (iset_offset s v). Proof. intros s v. unfold SAME. repeat split; reflexivity. Qed.
Lemma SAME_extra : forall s v, SAME s (iset_extra s v). Proof. intros s v. unfold SAME. repeat split; reflexivity. Qed.

Lemma IWS_same : forall s s', IWS s -> SAME s s' -> IWS s'.
Proof.
  intros s s' HS (Hm & Et & _). unfold tabs in Et. injection Et as El Ew Ec En Elc Edc Elb Edb.
  unfold IWS, tables_ok, tables_rep in *. rewrite Hm, El, Ew, Ec, En, Elc, Edc, Elb, Edb. exact HS.
Qed.

Lemma IWW_same : forall s s' r r', IWW s r -> SAME s s' -> same5 r r' -> IWW s' r'.
Proof.
  intros s s' r r' HW (_ & _ & E1 & E2 & E3 & E4) (P1 & P2 & _). unfold IWW in *. rewrite E1, E2, E3, E4, P1, P2.
  exact HW.
Qed.

Lemma IWS_bad : forall s s', IWS s -> SAME s s' -> IWS (iset_mode s' BAD).
Proof.
  intros s s' HS HSm. pose proof (IWS_same s s' HS HSm) as HS'. destruct HSm as (_ & Et & _).
  apply (IWS_nolen _ _ HS'); try reflexivity. cbn. right; right; right; right; reflexivity.
Qed.

(** the tables read through a state with the same [tabs] *)
Lemma tabs_code_at : forall s s', tabs s' = tabs s -> forall p i, code_at s' p i = code_at s p i.
Proof.
  intros s s' Et p i. unfold tabs in Et. injection Et as El Ew Ec En Elc Edc Elb Edb.
  rewrite !code_at_cat, Ec. reflexivity.
Qed.

Lemma land15 : forall x, 0 <= Z.land x 15 <= 15.
Proof.
  intros x. change (Z.land x 15) with (Z.land x (Z.ones 4)). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound x (2 ^ 4) ltac:(lia)). change (2 ^ 4) with 16 in *. lia.
Qed.

Lemma LT_term_L : forall e mb, is_linkop (code_op e) = false -> term_ok LENS mb e = true ->
  (negb (code_op e =? 0) && (Z.land (code_op e) 240 =? 0)) = false.
Proof.
  intros e mb NL TM. destruct (term_ok_LENS _ _ TM) as (_ & [(Oe & _) | [(Oe & _) | (Ie & _)]]).
  - rewrite Oe. reflexivity.
  - destruct (op_base_tests _ Oe) as (_ & _ & _ & -> & _). destruct (code_op e =? 0); reflexivity.
  - pose proof (land64_240 _ Ie). destruct (Z.eqb_spec (Z.land (code_op e) 240) 0); [lia|].
    destruct (code_op e =? 0); reflexivity.
Qed.
Lemma LT_link_L : forall e, 1 <= code_op e <= 15 -> (negb (code_op e =? 0) && (Z.land (code_op e) 240 =? 0)) = true.
Proof.
  intros e L. destruct (op_link_tests _ L) as (_ & _ & -> & NZ). destruct (Z.eqb_spec (code_op e) 0); [lia|].
  reflexivity.
Qed.
Lemma LT_term_D : forall e mb, is_linkop (code_op e) = false -> term_ok DISTS mb e = true ->
  (Z.land (code_op e) 240 =? 0) = false.
Proof.
  intros e mb NL TM. destruct (term_ok_DISTS _ _ TM) as (_ & [(Oe & _) | (Ie & _)]).
  - destruct (op_base_tests _ Oe) as (_ & _ & _ & -> & _). reflexivity.
  - pose proof (land64_240 _ Ie). destruct (Z.eqb_spec (Z.land (code_op e) 240) 0); [lia | reflexivity].
Qed.
Lemma LT_link_D : forall e, 1 <= code_op e <= 15 -> (Z.land (code_op e) 240 =? 0) = true.
Proof. intros e L. destruct (op_link_tests _ L) as (_ & _ & -> & _). reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(** ** the literal / length symbol *)
(* ------------------------------------------------------------------------ *)

Lemma lsym_fuel : forall w, IW w -> is_mode (w_s w) = LEN ->
  hpost (fun (here : Z) w' => IW w' /\ ir_have (w_r w') <= ir_have (w_r w) /\ muw w' < muw w
         /\ is_mode (w_s w') = LEN /\ 0 <= is_length (w_s w') < 2 ^ 16) (back_lsym_am w).
Proof.
  intros [s c r] H HM. destruct (IW_parts s c r H) as (HR & HI & HS & HW & HB). clear H.
  cbn [w_s w_r] in HM |- *.
  pose proof HS as (_ & Htok & _ & _ & _ & _ & Hrep).
  destruct (tables_ok_facts s (Htok HM)) as (LB & DB & (extL & TL) & _).
  destruct (Hrep HM) as [REPL _].
  assert (B8 : ir_bits r < 8) by (apply HB; rewrite HM; mode_tac).
  rewrite muw_mk, HM, modet_LEN.
  unfold back_lsym_am. rewrite abind_run. cbn [gs w_s].
  apply (decsym_spec (ir_next r + ir_have r) LENS _ LT_term_L LT_link_L _ _ s c r _ _ extL HR HI TL REPL).
  intros here r' HR' S' Hv' Ht' Hb' NL TM.
  cbv beta iota delta [abind us aret wset_s w_s w_c w_r]. cbn [hpost]. rewrite muw_mk.
  assert (SM : SAME s (iset_length s (code_val here))) by apply SAME_length.
  replace (is_mode (iset_length s (code_val here))) with LEN by (symmetry; exact HM).
  rewrite modet_LEN. pose proof (code_val_bound here) as CV.
  split; [apply (IW_mk (ir_next r + ir_have r)); [exact HR' | exact HI | exact (IWS_same _ _ HS SM)
                                                  | exact (IWW_same _ _ _ _ HW SM S') | intros _; exact (Hb' B8)] |].
  split; [lia|]. split; [lia|]. split; [reflexivity|]. cbn [is_length iset_length]. change (2 ^ 16) with 65536. lia.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** the distance *)
(* ------------------------------------------------------------------------ *)

Lemma abind_us : forall {B} f (k : unit -> AM B) s c r, abind (us f) k (mkW s c r) = k tt (mkW (f s) c r).
Proof. reflexivity. Qed.
Lemma abind_gs : forall {A B} (f : inflate_state -> A) (k : A -> AM B) s c r,
  abind (gs f) k (mkW s c r) = k (f s) (mkW s c r).
Proof. reflexivity. Qed.
Lemma abind_gr : forall {A B} (f : iregs -> A) (k : A -> AM B) s c r,
  abind (gr f) k (mkW s c r) = k (f r) (mkW s c r).
Proof. reflexivity. Qed.

Lemma pow2_le15 : forall x, 0 <= x <= 15 -> 2 ^ x <= 2 ^ 15.
Proof. intros x Hx. apply Z.pow_le_mono_r; lia. Qed.

(** a bad end inside LEN: [IW] with mode BAD *)
Lemma bad_post : forall NI s s1 c r r2 m, RB NI r2 -> INP NI c -> IWS s -> IWW s r -> SAME s s1 -> same5 r r2 ->
  IW (mkW (iset_mode s1 BAD) (icset_msg c m) r2).
Proof.
  intros NI s s1 c r r2 m HR HI HS HW SM S5. apply (IW_mk NI); [exact HR | exact HI | exact (IWS_bad _ _ HS SM)
                                                         | exact (IWW_same _ _ _ _ HW SM S5) |].
  cbn. intros X. exfalso. apply X. reflexivity.
Qed.

Lemma dist_fuel : forall op w, IW w -> is_mode (w_s w) = LEN -> 0 <= is_length (w_s w) < 2 ^ 16 ->
  hpost (fun (ok : bool) w' => IW w' /\ ir_have (w_r w') <= ir_have (w_r w) /\ muw w' <= muw w
         /\ (ok = true -> is_mode (w_s w') = LEN /\ 0 <= is_length (w_s w') < 2 ^ 31)) (back_dist_am op w).
Proof.
  intros op [s c r] H HM HL. destruct (IW_parts s c r H) as (HR & HI & HS & HW & HB). clear H.
  cbn [w_s w_r] in HM, HL |- *.
  pose proof HS as (_ & Htok & _ & _ & _ & _ & Hrep).
  destruct (tables_ok_facts s (Htok HM)) as (LB & DB & _ & (extD & TD)).
  destruct (Hrep HM) as [_ REPD].
  assert (B8 : ir_bits r < 8) by (apply HB; rewrite HM; mode_tac).
  rewrite muw_mk, HM, modet_LEN.
  set (NI := ir_next r + ir_have r) in *. clearbody NI.
  unfold back_dist_am. rewrite abind_us. cbv beta.
  apply (extra_spec NI); [exact HR | exact HI | cbn [is_extra iset_extra]; apply land15 |].
  intros s1 r1 Hs1 HR1 S1 Hv1 Ht1 Hb1.
  assert (SM1 : SAME s s1 /\ 0 <= is_length s1 < 2 ^ 16 + 2 ^ 15).
  { destruct Hs1 as [-> | (v & Hv & ->)].
    - split; [apply SAME_extra | cbn [is_length iset_extra]; lia].
    - cbn [is_extra iset_extra] in Hv. pose proof (pow2_le15 _ (land15 op)).
      split; [exact (SAME_trans _ _ _ (SAME_extra _ _) (SAME_length _ _))|].
      cbn [is_length iset_length iset_extra]. lia. }
  clear Hs1. destruct SM1 as [SM1 HL1].
  pose proof SM1 as (_ & Et & _). pose proof Et as Et'. unfold tabs in Et'.
  injection Et' as El Ew Ec En Elc Edc Elb Edb.
  assert (TD1 : tab_ok DISTS (fun i => code_at s1 (is_distcode s1) i) (is_distbits s1) extD = true).
  { rewrite Edc, Edb. apply (tab_ok_ext DISTS (fun i => code_at s (is_distcode s) i));
      [intros i _; apply tabs_code_at; exact Et | exact TD]. }
  assert (REPD1 : rep_ok (cat (is_codes s1) (is_distcode s1)) (is_distbits s1)) by (rewrite Ec, Edc, Edb; exact REPD).
  rewrite abind_gs. cbv beta.
  apply (decsym_spec NI DISTS _ LT_term_D LT_link_D _ _ s1 c r1 _ _ extD HR1 HI TD1 REPD1).
  intros here r2 HR2 S2 Hv2 Ht2 Hb2 NL TM. cbv beta.
  assert (S12 : same5 r r2) by (unfold same5 in *; lia).
  destruct (negb (Z.land (code_op here) 64 =? 0)).
  - cbv beta iota delta [abind go_bad set_msg set_mode uc us aret wset_s wset_c w_s w_c w_r]. cbn [hpost].
    rewrite muw_mk. replace (modet (is_mode (iset_mode s1 BAD))) with 0 by reflexivity.
    split; [exact (bad_post NI s s1 c r r2 _ HR2 HI HS HW SM1 S12)|].
    split; [lia|]. split; [lia|]. intros X; discriminate X.
  - rewrite abind_us. cbv beta. rewrite abind_us. cbv beta.
    apply (extra_spec NI); [exact HR2 | exact HI | cbn [is_extra iset_extra]; apply land15 |].
    intros s3 r3 Hs3 HR3 S3 Hv3 Ht3 Hb3.
    assert (SM3 : SAME s s3 /\ is_length s3 = is_length s1).
    { destruct Hs3 as [-> | (v & Hv & ->)].
      - split; [exact (SAME_trans _ _ _ SM1 (SAME_trans _ _ _ (SAME_offset _ _) (SAME_extra _ _))) | reflexivity].
      - split; [| reflexivity].
        exact (SAME_trans _ _ _ SM1 (SAME_trans _ _ _ (SAME_offset _ _)
                 (SAME_trans _ _ _ (SAME_extra _ _) (SAME_offset _ _)))). }
    clear Hs3. destruct SM3 as [SM3 HL3].
    assert (S13 : same5 r r3) by (unfold same5 in *; lia).
    rewrite abind_gs. cbv beta. rewrite abind_gr. cbv beta.
    destruct (_ <? _).
    + cbv beta iota delta [abind go_bad set_msg set_mode uc us aret wset_s wset_c w_s w_c w_r]. cbn [hpost].
      rewrite muw_mk. replace (modet (is_mode (iset_mode s3 BAD))) with 0 by reflexivity.
      split; [exact (bad_post NI s s3 c r r3 _ HR3 HI HS HW SM3 S13)|].
      split; [lia|]. split; [lia|]. intros X; discriminate X.
    + cbv beta iota delta [aret w_s w_c w_r]. cbn [hpost]. rewrite muw_mk.
      pose proof SM3 as (Hm3 & _). rewrite Hm3, HM, modet_LEN.
      split; [apply (IW_mk NI); [exact HR3 | exact HI | exact (IWS_same _ _ HS SM3) | exact (IWW_same _ _ _ _ HW SM3 S13)
                                 | intros _; exact (Hb3 (Hb2 (Hb1 B8)))] |].
      split; [lia|]. split; [lia|]. intros _. split; [reflexivity|]. rewrite HL3. lia.
Qed.
