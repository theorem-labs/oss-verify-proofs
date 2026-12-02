(** * spec/zmodel/InfBackArrs6 — inflateBack's model does not read the state's lens / work / codes before it writes
      them, VI: the callback layer and the theorem (g-residue,           ;        's ARRAYS_FREE)

    The two runs' callback states are related by [BX] (the same descriptors and [WK] records); at a step boundary
    by [BR] ([BX], the lengths, and LEN's tables when the mode is LEN).  Each step keeps [BR] ([back_step_rel]):
    - TYPE, STORED, LEN and the leaves run the same on [bwa b L W C] as on [b] and put the arrays back
      ([BC]: [lift_k_comm], [BC_lift_k], [BC_bwhile], ...), LEN under [LV] and keeping [tabs];
    - TABLE goes through [back_table_am_rel], CODELENS's loop ([back_codelens_rel], at most 316 trips of 321) and
      [back_tables_am_rel].
    The loop and the leave keep [BX], whose records agree on the return code, the window and the descriptors. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvKit
  InfBack InflateIeq InflateIeqKit InflateIeqArms1 InflateIeqArms2 InfBackArrs1 InfBackArrs2 InfBackArrs3 InfBackArrs4
  InfBackArrs5 ModelRel.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(* ------------------------------------------------------------------------ *)
(** ** record facts *)
(* ------------------------------------------------------------------------ *)

Lemma WK_wwa : forall w L W C, WK w (wwa w L W C).
Proof. intros [s c r] L W C. exact (WK_wa s L W C c r). Qed.

Lemma WK_ex : forall w1 w2, WK w1 w2 -> exists L W C, w2 = wwa w1 L W C.
Proof. intros w1 w2 H. exists (is_lens (w_s w2)), (is_work (w_s w2)), (is_codes (w_s w2)). exact (WK_split w1 w2 H). Qed.

Lemma WK_map : forall f : iw -> iw, (forall w L W C, f (wwa w L W C) = wwa (f w) L W C) ->
  forall w1 w2, WK w1 w2 -> WK (f w1) (f w2).
Proof. intros f Hf w1 w2 H. destruct (WK_ex w1 w2 H) as (L & W & C & ->). rewrite Hf. apply WK_wwa. Qed.

Lemma WK_set_ret : forall w1 w2 rc, WK w1 w2 -> WK (set_ret w1 rc) (set_ret w2 rc).
Proof. intros w1 w2 rc. apply (WK_map (fun w => set_ret w rc)). intros w L W C. apply set_ret_wa. Qed.
Lemma WK_null_in : forall w1 w2, WK w1 w2 -> WK (null_in w1) (null_in w2).
Proof. apply WK_map. intros w L W C. apply null_in_wa. Qed.
Lemma WK_refill : forall w1 w2 bytes, WK w1 w2 -> WK (refill w1 bytes) (refill w2 bytes).
Proof. intros w1 w2 bytes. apply (WK_map (fun w => refill w bytes)). intros w L W C. apply refill_wa. Qed.

Lemma CLR_refill : forall w1 w2 bytes, CLR w1 w2 -> CLR (refill w1 bytes) (refill w2 bytes).
Proof. intros w1 w2 bytes (K & R). split; [apply WK_refill; exact K | exact R]. Qed.
Lemma BADR_refill : forall w1 w2 bytes, BADR w1 w2 -> BADR (refill w1 bytes) (refill w2 bytes).
Proof. intros w1 w2 bytes (K & R). split; [apply WK_refill; exact K | exact R]. Qed.

Lemma AL3_wa : forall s s' L W C, AL3 (wa s L W C) -> AL3 (wa s' L W C).
Proof. intros [] [] L W C H. exact H. Qed.

Lemma pj_mode_mode : forall s m, is_mode (iset_mode s m) = m.
Proof. intros [] m; reflexivity. Qed.

Lemma type_comm : forall L W C w, back_type_am (wwa w L W C) = amap L W C (back_type_am w).
Proof. intros L W C [s c r]. exact (back_type_am_wa s c r L W C). Qed.
Lemma stored_comm : forall L W C w, back_stored_am (wwa w L W C) = amap L W C (back_stored_am w).
Proof. intros L W C [s c r]. exact (back_stored_am_wa s c r L W C). Qed.
Lemma go_bad_comm : forall m L W C w, go_bad m (wwa w L W C) = amap L W C (go_bad m w).
Proof. intros m L W C [[] c r]. reflexivity. Qed.

(** the indexed loop rule: the relation may name the trips left *)
Lemma iterK_nat_meas : forall {A1 A2 B1 B2} (RA : nat -> A1 -> A2 -> Prop) (RB : B1 -> B2 -> Prop) n
    (step1 : A1 -> A1 + B1) (step2 : A2 -> A2 + B2) a1 a2,
  (forall k a b, RA (S k) a b -> sum_rel (RA k) RB (step1 a) (step2 b)) -> RA n a1 a2 ->
  sum_rel (RA O) RB (iterK_nat n step1 a1) (iterK_nat n step2 a2).
Proof.
  intros A1 A2 B1 B2 RA RB n. induction n as [|n IH]; intros step1 step2 a1 a2 Hs Ha; cbn [iterK_nat].
  - exact Ha.
  - pose proof (Hs n a1 a2 Ha) as H. destruct (step1 a1) as [x1|y1], (step2 a2) as [x2|y2]; cbn [sum_rel] in H |- *;
      try contradiction.
    + apply IH; assumption.
    + exact H.
Qed.

Section BMLayer.
  Context {Ti To : Type}.
  Variable inf : Ti -> Ti * list Z.
  Variable outf : To -> list Z -> To * bool.

  Local Notation bstT := (@bst Ti To).
  Local Notation bresT A := (@bres Ti To A).
  Local Notation BMT A := (@BM Ti To A).

  (** the state with the arrays put back; an outcome likewise *)
  Definition bwa (b : bstT) (L W C : arr) : bstT := mkB (wwa (b_w b) L W C) (b_i b) (b_o b).
  Definition bmap {A} (L W C : arr) (r : bresT A) : bresT A :=
    match r with BOk _ a b => BOk A a (bwa b L W C) | BOut _ b => BOut A (bwa b L W C) end.
  (** a go-on outcome keeps [tabs] *)
  Definition btabs {A} (b : bstT) (r : bresT A) : Prop :=
    match r with BOk _ _ b' => tabs (w_s (b_w b')) = tabs (w_s (b_w b)) | BOut _ _ => True end.

  (** [m] commutes with putting the arrays back and keeps [tabs], from the states [P] holds of *)
  Definition BC {A} (P : inflate_state -> Prop) (L W C : arr) (m : BMT A) : Prop :=
    forall b : bstT, P (w_s (b_w b)) -> m (bwa b L W C) = bmap L W C (m b) /\ btabs b (m b).
  (** [P] reads [tabs] only *)
  Definition PT (P : inflate_state -> Prop) : Prop := forall s s', tabs s' = tabs s -> P s -> P s'.

  Lemma bwa_self : forall b : bstT, bwa b (is_lens (w_s (b_w b))) (is_work (w_s (b_w b))) (is_codes (w_s (b_w b))) = b.
  Proof. intros [[s c r] i o]. unfold bwa, wwa. cbn [b_w b_i b_o w_s w_c w_r]. rewrite wa_self. reflexivity. Qed.

  Lemma bwa_mode : forall (b : bstT) L W C, is_mode (w_s (b_w (bwa b L W C))) = is_mode (w_s (b_w b)).
  Proof. intros [[[] c r] i o] L W C. reflexivity. Qed.
  Lemma bwa_have : forall (b : bstT) L W C, is_have (w_s (b_w (bwa b L W C))) = is_have (w_s (b_w b)).
  Proof. intros [[[] c r] i o] L W C. reflexivity. Qed.
  Lemma bwa_nlen : forall (b : bstT) L W C, is_nlen (w_s (b_w (bwa b L W C))) = is_nlen (w_s (b_w b)).
  Proof. intros [[[] c r] i o] L W C. reflexivity. Qed.
  Lemma bwa_ndist : forall (b : bstT) L W C, is_ndist (w_s (b_w (bwa b L W C))) = is_ndist (w_s (b_w b)).
  Proof. intros [[[] c r] i o] L W C. reflexivity. Qed.

  Lemma BC_bind : forall {A B} P L W C (m : BMT A) (k : A -> BMT B),
    PT P -> BC P L W C m -> (forall a, BC P L W C (k a)) -> BC P L W C (bbind m k).
  Proof.
    intros A B P L W C m k HP Hm Hk b Pb. destruct (Hm b Pb) as [E T]. unfold bbind. rewrite E.
    destruct (m b) as [a b1|b1]; cbn [bmap btabs] in *.
    - destruct (Hk a b1 (HP _ _ T Pb)) as [E1 T1]. split; [exact E1|].
      destruct (k a b1) as [a2 b2|b2]; cbn [btabs] in *; [rewrite T1; exact T | exact I].
    - split; [reflexivity | exact I].
  Qed.

  Lemma BC_bseq : forall {B} P L W C (m : BMT unit) (k : BMT B),
    PT P -> BC P L W C m -> BC P L W C k -> BC P L W C (bseq m k).
  Proof. intros B P L W C m k HP Hm Hk. unfold bseq. apply BC_bind; [exact HP | exact Hm | intros _; exact Hk]. Qed.

  Lemma BC_bret : forall {A} P L W C (a : A), BC P L W C (bret a).
  Proof. intros A P L W C a b _. split; reflexivity. Qed.

  Lemma BC_bgets : forall {A} P L W C (f : iw -> A), (forall w, f (wwa w L W C) = f w) -> BC P L W C (bgets f).
  Proof.
    intros A P L W C f Hf b _. unfold bgets. cbn [bmap btabs].
    change (b_w (bwa b L W C)) with (wwa (b_w b) L W C). rewrite Hf. split; reflexivity.
  Qed.

  Lemma BC_bgets_id : forall {B} P L W C (k : iw -> BMT B),
    (forall w, k (wwa w L W C) = k w) -> (forall w, BC P L W C (k w)) -> BC P L W C (bbind (bgets (fun w => w)) k).
  Proof.
    intros B P L W C k Hk Hb b Pb. unfold bbind, bgets.
    change (b_w (bwa b L W C)) with (wwa (b_w b) L W C). rewrite Hk. exact (Hb (b_w b) b Pb).
  Qed.

  Lemma BC_bmod : forall P L W C (f : iw -> iw),
    (forall w, P (w_s w) -> f (wwa w L W C) = wwa (f w) L W C) -> (forall w, tabs (w_s (f w)) = tabs (w_s w)) ->
    BC P L W C (bmod f).
  Proof.
    intros P L W C f Hf Ht b Pb. unfold bmod. cbn [bmap btabs].
    change (b_w (bwa b L W C)) with (wwa (b_w b) L W C). rewrite (Hf _ Pb).
    split; [reflexivity | exact (Ht (b_w b))].
  Qed.

  Lemma lift_k_comm : forall {A} (a : AM A) L W C, (forall w, a (wwa w L W C) = amap L W C (a w)) ->
    forall k (b : bstT), lift_k inf k a (bwa b L W C) = bmap L W C (lift_k inf k a b).
  Proof.
    intros A a L W C H. induction k as [|k IH]; intros b; cbn [lift_k];
      change (b_w (bwa b L W C)) with (wwa (b_w b) L W C); change (b_i (bwa b L W C)) with (b_i b);
      change (b_o (bwa b L W C)) with (b_o b); rewrite H;
      destruct (a (b_w b)) as [x w'|w'|rc w']; cbn [amap bmap]; try reflexivity;
      try (rewrite set_ret_wa; reflexivity);
      destruct (inf (b_i b)) as [i' bytes]; destruct bytes as [|y ys]; cbv beta iota;
      try (rewrite null_in_wa, set_ret_wa; reflexivity).
    rewrite refill_wa. exact (IH (mkB (refill (b_w b) (y :: ys)) i' (b_o b))).
  Qed.

  Lemma BC_lift_k : forall {A} (a : AM A) P L W C,
    (forall w, P (w_s w) -> a (wwa w L W C) = amap L W C (a w) /\ atabs (w_s w) (a w)) ->
    forall k, BC P L W C (lift_k inf k a).
  Proof.
    intros A a P L W C H. induction k as [|k IH]; intros b Pb; destruct (H (b_w b) Pb) as [E T]; cbn [lift_k];
      change (b_w (bwa b L W C)) with (wwa (b_w b) L W C); change (b_i (bwa b L W C)) with (b_i b);
      change (b_o (bwa b L W C)) with (b_o b); rewrite E;
      destruct (a (b_w b)) as [x w'|w'|rc w']; cbn [amap atabs bmap btabs] in *;
      try (split; [reflexivity | exact T]);
      try (rewrite set_ret_wa; split; [reflexivity | exact I]);
      destruct (inf (b_i b)) as [i' bytes]; destruct bytes as [|y ys]; cbv beta iota;
      try (rewrite null_in_wa, set_ret_wa; split; [reflexivity | exact I]).
    rewrite refill_wa. destruct (IH (mkB (refill (b_w b) (y :: ys)) i' (b_o b)) Pb) as [E1 T1].
    split; [exact E1 | exact T1].
  Qed.

  Lemma BC_lift : forall {A} (a : AM A) P L W C,
    (forall w, P (w_s w) -> a (wwa w L W C) = amap L W C (a w) /\ atabs (w_s w) (a w)) ->
    BC P L W C (lift inf a).
  Proof. intros A a P L W C H. unfold lift. apply BC_lift_k. exact H. Qed.

  Lemma BC_PULL : forall P L W C, BC P L W C (PULL inf).
  Proof.
    intros P L W C b _. unfold PULL. cbv beta zeta. change (b_w (bwa b L W C)) with (wwa (b_w b) L W C).
    change (b_i (bwa b L W C)) with (b_i b). change (b_o (bwa b L W C)) with (b_o b).
    change (ir_have (w_r (wwa (b_w b) L W C))) with (ir_have (w_r (b_w b))).
    destruct (ir_have (w_r (b_w b)) =? 0); [|split; reflexivity].
    destruct (inf (b_i b)) as [i' bytes]. destruct bytes as [|y ys].
    - rewrite null_in_wa, set_ret_wa. split; reflexivity.
    - rewrite refill_wa. split; reflexivity.
  Qed.

  Lemma BC_ROOM : forall P L W C, BC P L W C (ROOM outf).
  Proof.
    intros P L W C [[s c r] i o] _. destruct s. unfold ROOM, bmap, btabs, bwa, wwa, wa. cbn.
    destruct (ir_left r =? 0); cbn; [|split; reflexivity].
    match goal with |- context [outf o ?sl] => destruct (outf o sl) as [o' stop] end.
    destruct stop; cbn; split; reflexivity.
  Qed.

  Lemma BC_bwhile : forall P L W C fuel (cond : iw -> bool) (body : BMT unit),
    PT P -> (forall w, cond (wwa w L W C) = cond w) -> BC P L W C body -> BC P L W C (bwhile fuel cond body).
  Proof.
    intros P L W C fuel cond body HP Hc Hb b Pb. unfold bwhile.
    pose (RA := fun (a1 a2 : bstT) => a1 = bwa a2 L W C /\ P (w_s (b_w a2)) /\ tabs (w_s (b_w a2)) = tabs (w_s (b_w b))).
    pose (RB := fun (r1 r2 : bresT unit) => r1 = bmap L W C r2 /\ btabs b r2).
    match goal with |- iterZ _ ?st ?d (bwa b L W C) = _ /\ _ => set (ST := st); set (D := d) end.
    enough (G : RB (iterZ fuel ST D (bwa b L W C)) (iterZ fuel ST D b)) by exact G.
    apply (iterZ_rel RA RB).
    - intros a1 a2 (-> & Pa & Ta). unfold ST. cbv beta.
      change (b_w (bwa a2 L W C)) with (wwa (b_w a2) L W C). rewrite Hc.
      destruct (cond (b_w a2)).
      + destruct (Hb a2 Pa) as [E T]. rewrite E. destruct (body a2) as [u b'|b']; cbn [bmap btabs sum_rel] in *.
        * unfold RA. split; [reflexivity|]. split; [exact (HP _ _ T Pa)|]. rewrite T. exact Ta.
        * unfold RB. split; [reflexivity | exact I].
      + cbn [sum_rel]. unfold RB. split; [reflexivity|]. exact Ta.
    - intros a1 a2 (-> & Pa & Ta). unfold RB, D. split; [reflexivity | exact Ta].
    - unfold RA. split; [reflexivity|]. split; [exact Pb | reflexivity].
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** ** STORED and LEN *)
  (* ------------------------------------------------------------------------ *)

  Lemma PT_True : PT (fun _ => True).
  Proof. intros s s' _ _. exact I. Qed.
  Lemma PT_LV : forall L W C, PT (fun s => LV s (wa s L W C)).
  Proof. intros L W C s s' E H. exact (LV_tabs s s' L W C E H). Qed.

  Lemma BC_setmode : forall P L W C m, BC P L W C (bmod (fun w => wset_s w (iset_mode (w_s w) m))).
  Proof.
    intros P L W C m. apply BC_bmod.
    - intros w _. exact (setmode_wa w m L W C).
    - intros w. exact (iset_mode_tabs (w_s w) m).
  Qed.

  Lemma back_STORED_BC : forall L W C, BC (fun _ => True) L W C (back_STORED inf outf).
  Proof.
    intros L W C. unfold back_STORED. apply BC_bind; [exact PT_True| |].
    { apply BC_lift. intros [s c r] _. split; [exact (back_stored_am_wa s c r L W C) | exact (back_stored_am_tabs s c r)]. }
    intros ok. destruct ok; [| apply BC_bret].
    apply BC_bseq; [exact PT_True | | apply BC_setmode].
    apply BC_bwhile; [exact PT_True | intros w; cbn [wwa w_s]; rewrite wa_length; reflexivity |].
    apply BC_bseq; [exact PT_True | apply BC_PULL |]. apply BC_bseq; [exact PT_True | apply BC_ROOM |].
    apply BC_bmod; [intros w _; apply stored_copy_wa | apply stored_copy_tabs].
  Qed.

  Lemma back_LEN_BC : forall L W C, BC (fun s => LV s (wa s L W C)) L W C (back_LEN inf outf).
  Proof.
    intros L W C. pose proof (PT_LV L W C) as HP. unfold back_LEN.
    apply BC_bgets_id; [intros w; reflexivity|]. intros w. cbv beta.
    destruct ((6 <=? ir_have (w_r w)) && (258 <=? ir_left (w_r w))).
    { apply BC_bmod; [intros w0 HV; exact (back_fast_wa w0 L W C HV) | apply back_fast_tabs]. }
    apply BC_bind; [exact HP| |].
    { apply BC_lift. intros [s c r] (TL & TD & D).
      split; [exact (back_lsym_am_wa s c r L W C TL D) | exact (back_lsym_am_tabs s c r)]. }
    intros here. cbv zeta. destruct (code_op here =? 0).
    { apply BC_bseq; [exact HP | apply BC_ROOM |]. apply BC_bind; [exact HP | |].
      - apply BC_bgets. intros w0. exact (wa_length (w_s w0) L W C).
      - intros v. apply BC_bmod; [intros w0 _; apply put_byte_wa | intros w0; apply put_byte_tabs]. }
    destruct (negb (Z.land (code_op here) 32 =? 0)); [apply BC_setmode|].
    destruct (negb (Z.land (code_op here) 64 =? 0)).
    { apply BC_lift. intros [s c r] _. split; [apply go_bad_comm | apply go_bad_tabs]. }
    apply BC_bind; [exact HP| |].
    { apply BC_lift. intros [s c r] (TL & TD & D).
      split; [exact (back_dist_am_wa (code_op here) s c r L W C TD D) | exact (back_dist_am_tabs (code_op here) s c r)]. }
    intros ok. destruct ok; [| apply BC_bret]. cbv zeta.
    assert (TR : BC (fun s => LV s (wa s L W C)) L W C (bseq (ROOM outf) (bmod match_copy_trip))).
    { apply BC_bseq; [exact HP | apply BC_ROOM |].
      apply BC_bmod; [intros w0 _; apply match_copy_trip_wa | apply match_copy_trip_tabs]. }
    apply BC_bseq; [exact HP | exact TR |].
    apply BC_bwhile; [exact HP | intros w0; cbn [wwa w_s]; rewrite wa_length; reflexivity | exact TR].
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** ** the relations *)
  (* ------------------------------------------------------------------------ *)

  Definition BX (b1 b2 : bstT) : Prop := b_i b2 = b_i b1 /\ b_o b2 = b_o b1 /\ WK (b_w b1) (b_w b2).
  Definition BRel {A} (Q : A -> bstT -> bstT -> Prop) (r1 r2 : bresT A) : Prop :=
    match r1, r2 with
    | BOk _ a1 b1, BOk _ a2 b2 => a2 = a1 /\ Q a1 b1 b2
    | BOut _ b1, BOut _ b2 => BX b1 b2
    | _, _ => False
    end.
  (** at a step boundary *)
  Definition BR (b1 b2 : bstT) : Prop :=
    BX b1 b2 /\ AL3 (w_s (b_w b1)) /\ AL3 (w_s (b_w b2)) /\
    (is_mode (w_s (b_w b1)) = LEN -> LV (w_s (b_w b1)) (w_s (b_w b2))).

  Lemma BX_bwa : forall (b : bstT) L W C, BX b (bwa b L W C).
  Proof. intros [w i o] L W C. split; [reflexivity|]. split; [reflexivity|]. apply WK_wwa. Qed.

  Lemma BX_ex : forall b1 b2 : bstT, BX b1 b2 -> exists L W C, b2 = bwa b1 L W C.
  Proof.
    intros [w1 i1 o1] [w2 i2 o2] (Ei & Eo & K). cbn [b_i b_o b_w] in *. subst i2 o2.
    destruct (WK_ex w1 w2 K) as (L & W & C & ->). exists L, W, C. reflexivity.
  Qed.

  Lemma BRel_bmap : forall {A} (Q : A -> bstT -> bstT -> Prop) (r : bresT A) L W C,
    (match r with BOk _ a b' => Q a b' (bwa b' L W C) | BOut _ _ => True end) -> BRel Q r (bmap L W C r).
  Proof. intros A Q [a b'|b'] L W C H; cbn [bmap BRel]; [split; [reflexivity | exact H] | apply BX_bwa]. Qed.

  Lemma BRel_mono : forall {A} (Q1 Q2 : A -> bstT -> bstT -> Prop) r1 r2,
    (forall a b1 b2, Q1 a b1 b2 -> Q2 a b1 b2) -> BRel Q1 r1 r2 -> BRel Q2 r1 r2.
  Proof.
    intros A Q1 Q2 [a1 b1|b1] [a2 b2|b2] H R; cbn [BRel] in *; try contradiction; [| exact R].
    destruct R as [E R]. split; [exact E | apply H; exact R].
  Qed.

  Lemma BRel_bind : forall {A B} (Q1 : A -> bstT -> bstT -> Prop) (Q : B -> bstT -> bstT -> Prop)
      (m : BMT A) (k : A -> BMT B) b1 b2,
    BRel Q1 (m b1) (m b2) -> (forall a b1' b2', Q1 a b1' b2' -> BRel Q (k a b1') (k a b2')) ->
    BRel Q (bbind m k b1) (bbind m k b2).
  Proof.
    intros A B Q1 Q m k b1 b2 R H. unfold bbind.
    destruct (m b1) as [a1 c1|c1], (m b2) as [a2 c2|c2]; cbn [BRel] in R; try contradiction.
    - destruct R as [-> R]. apply H. exact R.
    - exact R.
  Qed.

  (** an input helper in lock step *)
  Lemma lift_k_rel : forall {A} (a : AM A) (Pre : iw -> iw -> Prop) (Q : A -> iw -> iw -> Prop),
    (forall w1 w2, Pre w1 w2 -> RRb Q (a w1) (a w2)) ->
    (forall w1 w2 bytes, Pre w1 w2 -> Pre (refill w1 bytes) (refill w2 bytes)) ->
    forall k (b1 b2 : bstT), b_i b2 = b_i b1 -> b_o b2 = b_o b1 -> Pre (b_w b1) (b_w b2) ->
    BRel (fun x b1' b2' => b_i b2' = b_i b1' /\ b_o b2' = b_o b1' /\ Q x (b_w b1') (b_w b2'))
         (lift_k inf k a b1) (lift_k inf k a b2).
  Proof.
    intros A a Pre Q HR Hf. induction k as [|k IH]; intros b1 b2 Ei Eo Hp; cbn [lift_k];
      pose proof (HR _ _ Hp) as R;
      destruct (a (b_w b1)) as [x1 w1'|w1'|rc1 w1'], (a (b_w b2)) as [x2 w2'|w2'|rc2 w2']; cbn [RRb] in R;
      try contradiction;
      try (destruct R as [E R]; cbn [BRel bset_w b_i b_o b_w]; split; [exact E|];
           split; [exact Ei|]; split; [exact Eo | exact R]);
      try (destruct R as [-> R]; cbn [BRel bset_w b_i b_o b_w]; split; [exact Ei|]; split; [exact Eo|];
           apply WK_set_ret; exact R);
      rewrite Ei; destruct (inf (b_i b1)) as [i' bytes]; destruct bytes as [|y ys]; cbv beta iota;
      try (cbn [BRel b_i b_o b_w]; split; [reflexivity|]; split; [exact Eo|];
           apply WK_set_ret; apply WK_null_in; exact R).
    apply IH; [reflexivity | exact Eo | apply Hf; exact Hp].
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** ** TABLE *)
  (* ------------------------------------------------------------------------ *)

  Definition CQ (u : unit) (b1 b2 : bstT) : Prop :=
    b_i b2 = b_i b1 /\ b_o b2 = b_o b1 /\
    ((CLR (b_w b1) (b_w b2) /\ is_nlen (w_s (b_w b1)) + is_ndist (w_s (b_w b1)) <= is_have (w_s (b_w b1))) \/
     BADR (b_w b1) (b_w b2)).

  Lemma back_codelens_rel : forall b1 b2 : bstT, b_i b2 = b_i b1 -> b_o b2 = b_o b1 -> CLR (b_w b1) (b_w b2) ->
    BRel CQ (back_codelens inf b1) (back_codelens inf b2).
  Proof.
    intros b1 b2 Ei Eo CL. unfold back_codelens. rewrite !iterZ_nat.
    pose (RA := fun (k : nat) (a1 a2 : bstT) => b_i a2 = b_i a1 /\ b_o a2 = b_o a1 /\ CLR (b_w a1) (b_w a2) /\
                                                316 - is_have (w_s (b_w a1)) < Z.of_nat k).
    match goal with |- context [iterK_nat _ ?st b1] => set (ST := st) end.
    assert (STEP : forall k a1 a2, RA (S k) a1 a2 -> sum_rel (RA k) (BRel CQ) (ST a1) (ST a2)).
    { intros k a1 a2 (Ei' & Eo' & CLa & Hk). unfold ST. cbv beta zeta.
      destruct (BX_ex a1 a2 (conj Ei' (conj Eo' (proj1 CLa)))) as (L & W & C & ->).
      rewrite bwa_have, bwa_nlen, bwa_ndist.
      destruct (Z.ltb_spec (is_have (w_s (b_w a1))) (is_nlen (w_s (b_w a1)) + is_ndist (w_s (b_w a1)))) as [LT|GE];
        cbv beta iota.
      - pose (PreC := fun w1 w2 => CLR w1 w2 /\ is_have (w_s w1) = is_have (w_s (b_w a1)) /\
                                   is_have (w_s w1) < is_nlen (w_s w1) + is_ndist (w_s w1)).
        pose (QC := fun (ok : bool) w1 w2 => if ok then CLR w1 w2 /\ is_have (w_s (b_w a1)) < is_have (w_s w1)
                                              else BADR w1 w2).
        assert (PRE : forall w1 w2, PreC w1 w2 -> RRb QC (codelens_body w1) (codelens_body w2)).
        { unfold PreC, QC. intros w1 w2 (CLw & Hh & Hlt). destruct (WK_ex _ _ (proj1 CLw)) as (L' & W' & C' & ->).
          destruct w1 as [s c r]. cbn [w_s] in Hh, Hlt.
          pose proof (codelens_body_rel s L' W' C' c r CLw Hlt) as R. rewrite Hh in R. exact R. }
        assert (REF : forall w1 w2 bytes, PreC w1 w2 -> PreC (refill w1 bytes) (refill w2 bytes)).
        { unfold PreC. intros w1 w2 bytes (CLw & Hh & Hlt). split; [apply CLR_refill; exact CLw|].
          split; [exact Hh | exact Hlt]. }
        pose proof (lift_k_rel codelens_body PreC QC PRE REF 64 a1 (bwa a1 L W C) eq_refl eq_refl
                      (conj CLa (conj eq_refl LT))) as LR.
        unfold lift. revert LR.
        destruct (lift_k inf 64 codelens_body a1) as [ok1 c1|c1], (lift_k inf 64 codelens_body (bwa a1 L W C))
          as [ok2 c2|c2]; intros LR; cbn [BRel] in LR; try contradiction.
        + destruct LR as [-> (Ei2 & Eo2 & Q)]. destruct ok1; cbv beta iota; cbn [sum_rel].
          * destruct Q as [CLc Hgt]. unfold RA. split; [exact Ei2|]. split; [exact Eo2|]. split; [exact CLc|].
            rewrite Nat2Z.inj_succ in Hk. lia.
          * cbn [BRel]. split; [reflexivity|]. unfold CQ. split; [exact Ei2|]. split; [exact Eo2|]. right. exact Q.
        + cbv beta iota. cbn [sum_rel BRel]. exact LR.
      - cbn [sum_rel BRel]. split; [reflexivity|]. unfold CQ. split; [exact Ei'|]. split; [exact Eo'|].
        left. split; [exact CLa | lia]. }
    assert (INIT : RA (Z.to_nat 321) b1 b2).
    { unfold RA. split; [exact Ei|]. split; [exact Eo|]. split; [exact CL|].
      destruct CL as (_ & _ & _ & _ & _ & _ & _ & H0 & _). rewrite Z2Nat.id by lia. lia. }
    pose proof (iterK_nat_meas RA (BRel CQ) (Z.to_nat 321) ST ST b1 b2 STEP INIT) as M.
    revert M. destruct (iterK_nat (Z.to_nat 321) ST b1) as [x1|y1], (iterK_nat (Z.to_nat 321) ST b2) as [x2|y2];
      intros M; cbn [sum_rel] in M; try contradiction; [| exact M].
    cbv beta. cbn [BRel]. split; [reflexivity|]. destruct M as (Ei' & Eo' & CLx & Hk). cbn [Z.of_nat] in Hk.
    unfold CQ. split; [exact Ei'|]. split; [exact Eo'|]. left. split; [exact CLx|].
    destruct CLx as (_ & _ & _ & _ & _ & _ & _ & _ & HNL & HND & _). lia.
  Qed.

  Lemma back_TABLE_rel : forall (b1 : bstT) L W C, is_mode (w_s (b_w b1)) = TABLE -> AL3 (w_s (b_w b1)) ->
    AL3 (wa (w_s (b_w b1)) L W C) -> BRel (fun _ => BR) (back_TABLE inf b1) (back_TABLE inf (bwa b1 L W C)).
  Proof.
    intros b1 L W C HM A1 A2. unfold back_TABLE.
    apply (BRel_bind (fun (ok : bool) b1' b2' => b_i b2' = b_i b1' /\ b_o b2' = b_o b1' /\
                        (fun (ok : bool) w1 w2 => if ok then CLR w1 w2 else BADR w1 w2) ok (b_w b1') (b_w b2'))).
    { unfold lift.
      apply (lift_k_rel back_table_am (fun w1 w2 => WK w1 w2 /\ is_mode (w_s w1) = TABLE /\ AL3 (w_s w1) /\ AL3 (w_s w2))
                        (fun (ok : bool) w1 w2 => if ok then CLR w1 w2 else BADR w1 w2)).
      - intros w1 w2 (K & HM' & B1 & B2). destruct (WK_ex _ _ K) as (L' & W' & C' & ->). destruct w1 as [s c r].
        exact (back_table_am_rel s L' W' C' c r HM' B1 B2).
      - intros w1 w2 bytes (K & R). split; [apply WK_refill; exact K | exact R].
      - reflexivity.
      - reflexivity.
      - split; [apply WK_wwa|]. split; [exact HM|]. split; [exact A1 | exact A2]. }
    intros ok c1 c2 (Ei & Eo & Q). destruct ok; cbv beta iota.
    - unfold bseq. apply (BRel_bind CQ); [apply back_codelens_rel; [exact Ei | exact Eo | exact Q]|].
      intros [] d1 d2 (Ei' & Eo' & Q').
      apply (BRel_mono (fun _ b1' b2' => b_i b2' = b_i b1' /\ b_o b2' = b_o b1' /\ TQ (b_w b1') (b_w b2'))).
      { intros [] e1 e2 (Ei2 & Eo2 & K & B1 & B2 & LVi). unfold BR, BX.
        split; [split; [exact Ei2|]; split; [exact Eo2 | exact K]|]. split; [exact B1|]. split; [exact B2 | exact LVi]. }
      unfold lift.
      apply (lift_k_rel back_tables_am
               (fun w1 w2 => (CLR w1 w2 /\ is_nlen (w_s w1) + is_ndist (w_s w1) <= is_have (w_s w1)) \/ BADR w1 w2)
               (fun (_ : unit) w1 w2 => TQ w1 w2)).
      + intros w1 w2 H. assert (K : WK w1 w2) by (destruct H as [[[K _] _] | [K _]]; exact K).
        destruct (WK_ex _ _ K) as (L' & W' & C' & ->). destruct w1 as [s c r].
        exact (back_tables_am_rel s L' W' C' c r H).
      + intros w1 w2 bytes [[CLw Hv] | Bw]; [left; split; [apply CLR_refill; exact CLw | exact Hv]
                                             | right; apply BADR_refill; exact Bw].
      + exact Ei'.
      + exact Eo'.
      + exact Q'.
    - cbv delta [bret]. cbn [BRel]. split; [reflexivity|]. destruct Q as (K & B1 & B2 & HB). unfold BR, BX.
      split; [split; [exact Ei|]; split; [exact Eo | exact K]|]. split; [exact B1|]. split; [exact B2|].
      intros X. rewrite HB in X. unfold BAD, LEN in X. discriminate X.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (** ** a step, the loop, the leave *)
  (* ------------------------------------------------------------------------ *)

  Lemma lift_k_post : forall {A} (a : AM A) (Q : A -> iw -> Prop),
    (forall w, match a w with ARun x w' => Q x w' | _ => True end) ->
    forall k (b : bstT), match lift_k inf k a b with BOk _ x b' => Q x (b_w b') | BOut _ _ => True end.
  Proof.
    intros A a Q H. induction k as [|k IH]; intros b; cbn [lift_k]; pose proof (H (b_w b)) as Hb;
      destruct (a (b_w b)) as [x w'|w'|rc w']; try exact Hb; try exact I;
      destruct (inf (b_i b)) as [i' bytes]; destruct bytes as [|y ys]; cbv beta iota; try exact I.
    apply IH.
  Qed.

  Lemma back_STORED_mode : forall b : bstT,
    match back_STORED inf outf b with BOk _ _ b' => is_mode (w_s (b_w b')) <> LEN | BOut _ _ => True end.
  Proof.
    intros b. unfold back_STORED, bbind at 1, lift.
    assert (SP : forall w, match back_stored_am w with
                           | ARun x w' => (fun (ok : bool) w' => ok = false -> is_mode (w_s w') = BAD) x w'
                           | _ => True end) by (intros [s c r]; exact (back_stored_am_bad s c r)).
    pose proof (lift_k_post back_stored_am (fun (ok : bool) w' => ok = false -> is_mode (w_s w') = BAD) SP 64 b)
      as POST.
    revert POST. destruct (lift_k inf 64 back_stored_am b) as [ok b1|b1]; intros POST; cbv beta iota; [|exact I].
    destruct ok; cbv beta iota.
    - unfold bseq, bbind.
      match goal with |- context [bwhile ?n ?c ?bd b1] => destruct (bwhile n c bd b1) as [u b2|b2] end;
        cbv beta iota; [|exact I].
      unfold bmod. cbv beta iota. cbn [bset_w b_w wset_s w_s]. rewrite pj_mode_mode. unfold TYPE, LEN. discriminate.
    - cbv delta [bret]. cbv beta iota. intros X. rewrite (POST eq_refl) in X. unfold BAD, LEN in X. discriminate X.
  Qed.

  Lemma BR_tabs : forall (b b' : bstT) L W C, AL3 (w_s (b_w b)) -> AL3 (wa (w_s (b_w b)) L W C) ->
    tabs (w_s (b_w b')) = tabs (w_s (b_w b)) ->
    (is_mode (w_s (b_w b')) = LEN -> LV (w_s (b_w b')) (wa (w_s (b_w b')) L W C)) -> BR b' (bwa b' L W C).
  Proof.
    intros b b' L W C A1 A2 T H. unfold BR. split; [apply BX_bwa|]. split.
    - destruct (AL3_tabs _ _ T) as (E1 & E2 & E3). destruct A1 as (F1 & F2 & F3). unfold AL3.
      rewrite E1, E2, E3. split; [exact F1|]. split; [exact F2 | exact F3].
    - split; [exact (AL3_wa (w_s (b_w b)) (w_s (b_w b')) L W C A2) | exact H].
  Qed.

  Lemma step_comm : forall (m : BMT unit) (b1 : bstT) L W C, m (bwa b1 L W C) = bmap L W C (m b1) ->
    (match m b1 with BOk _ _ b' => BR b' (bwa b' L W C) | BOut _ _ => True end) ->
    BRel (fun _ => BR) (bseq m (bret true) b1) (bseq m (bret true) (bwa b1 L W C)).
  Proof.
    intros m b1 L W C E H. unfold bseq, bbind. rewrite E.
    destruct (m b1) as [u b'|b']; cbn [bmap]; cbv beta iota delta [bret]; cbn [BRel];
      [split; [reflexivity | exact H] | apply BX_bwa].
  Qed.

  Lemma bleave_rel : forall rc (b1 : bstT) L W C,
    BRel (fun (_ : bool) => BR) (@bleave Ti To bool rc b1) (@bleave Ti To bool rc (bwa b1 L W C)).
  Proof.
    intros rc b1 L W C. unfold bleave. cbn [BRel]. unfold BX. cbn [bset_w b_i b_o b_w].
    split; [reflexivity|]. split; [reflexivity|].
    change (b_w (bwa b1 L W C)) with (wwa (b_w b1) L W C). apply WK_set_ret. apply WK_wwa.
  Qed.

  Lemma back_step_rel : forall b1 b2 : bstT, BR b1 b2 -> BRel (fun _ => BR) (back_step inf outf b1) (back_step inf outf b2).
  Proof.
    intros b1 b2 (BXp & AL1 & AL2 & LVp). destruct (BX_ex _ _ BXp) as (L & W & C & ->). clear BXp.
    change (AL3 (wa (w_s (b_w b1)) L W C)) in AL2.
    change (is_mode (w_s (b_w b1)) = LEN -> LV (w_s (b_w b1)) (wa (w_s (b_w b1)) L W C)) in LVp.
    unfold back_step, bbind, bgets. cbv beta iota. rewrite bwa_mode.
    destruct (is_mode (w_s (b_w b1)) =? TYPE) eqn:ET; cbv beta iota.
    { apply step_comm; [unfold lift; apply lift_k_comm; apply type_comm|].
      assert (AL1' : AL3 (wa (w_s (b_w b1)) (is_lens (w_s (b_w b1))) (is_work (w_s (b_w b1))) (is_codes (w_s (b_w b1)))))
        by (rewrite wa_self; exact AL1).
      pose proof (lift_k_comm back_type_am _ _ _ (type_comm (is_lens (w_s (b_w b1))) (is_work (w_s (b_w b1)))
                    (is_codes (w_s (b_w b1)))) 64 b1) as SELF.
      rewrite bwa_self in SELF.
      assert (TP : forall w, match back_type_am w with
                             | ARun x w' => (fun (_ : unit) w' => is_mode (w_s w') = LEN ->
                                              TVL (w_s w') /\ TVD (w_s w') /\ ~ dyn (w_s w')) x w'
                             | _ => True end) by (intros [s c r]; exact (back_type_am_len s c r)).
      pose proof (lift_k_post back_type_am (fun (_ : unit) w' => is_mode (w_s w') = LEN ->
                    TVL (w_s w') /\ TVD (w_s w') /\ ~ dyn (w_s w')) TP 64 b1) as POST.
      unfold lift. revert SELF POST. destruct (lift_k inf 64 back_type_am b1) as [u b'|b']; intros SELF POST; [|exact I].
      cbn [bmap] in SELF. injection SELF as SE.
      unfold BR. split; [apply BX_bwa|]. split.
      - rewrite SE. exact (AL3_wa (w_s (b_w b1)) (w_s (b_w b')) _ _ _ AL1').
      - split; [exact (AL3_wa (w_s (b_w b1)) (w_s (b_w b')) L W C AL2)|].
        intros HM. destruct (POST HM) as (T1 & T2 & ND).
        split; [exact T1|]. split; [exact T2|]. intros D. exfalso. exact (ND D). }
    destruct (is_mode (w_s (b_w b1)) =? STORED) eqn:ES; cbv beta iota.
    { destruct (back_STORED_BC L W C b1 I) as [E T]. apply step_comm; [exact E|].
      pose proof (back_STORED_mode b1) as MD. revert T MD.
      destruct (back_STORED inf outf b1) as [u b'|b']; intros T MD; [|exact I]. cbn [btabs] in T.
      apply (BR_tabs b1 b' L W C AL1 AL2 T). intros X. exfalso. exact (MD X). }
    destruct (is_mode (w_s (b_w b1)) =? TABLE) eqn:ETb; cbv beta iota.
    { unfold bseq. apply (BRel_bind (fun _ => BR)).
      - apply back_TABLE_rel; [apply Z.eqb_eq; exact ETb | exact AL1 | exact AL2].
      - intros [] c1 c2 H. cbv beta delta [bret]. cbn [BRel]. split; [reflexivity | exact H]. }
    destruct (is_mode (w_s (b_w b1)) =? LEN) eqn:EL; cbv beta iota.
    { assert (HV : LV (w_s (b_w b1)) (wa (w_s (b_w b1)) L W C)) by (apply LVp; apply Z.eqb_eq; exact EL).
      destruct (back_LEN_BC L W C b1 HV) as [E T]. apply step_comm; [exact E|].
      revert T. destruct (back_LEN inf outf b1) as [u b'|b']; intros T; [|exact I]. cbn [btabs] in T.
      apply (BR_tabs b1 b' L W C AL1 AL2 T). intros _. exact (LV_tabs _ _ L W C T HV). }
    destruct (is_mode (w_s (b_w b1)) =? DONE); cbv beta iota; [apply bleave_rel|].
    destruct (is_mode (w_s (b_w b1)) =? BAD); cbv beta iota; apply bleave_rel.
  Qed.

  Lemma back_loop_rel : forall fuel (b1 b2 : bstT), BR b1 b2 -> BX (back_loop inf outf fuel b1) (back_loop inf outf fuel b2).
  Proof.
    intros fuel b1 b2 H. unfold back_loop. apply (iterZ_rel BR BX).
    - intros a1 a2 Ha. pose proof (back_step_rel a1 a2 Ha) as R.
      destruct (back_step inf outf a1) as [x1 c1|c1], (back_step inf outf a2) as [x2 c2|c2]; cbn [BRel] in R;
        try contradiction; cbn [sum_rel]; [exact (proj2 R) | exact R].
    - intros a1 a2 (BXa & _). destruct (BX_ex _ _ BXa) as (L & W & C & ->). unfold BX. cbn [bset_w b_i b_o b_w].
      split; [reflexivity|]. split; [reflexivity|].
      change (b_w (bwa a1 L W C)) with (wwa (b_w a1) L W C). apply WK_set_ret. apply WK_wwa.
    - exact H.
  Qed.

  Lemma back_leave_wa : forall (b : bstT) L W C, back_leave outf (bwa b L W C) = bwa (back_leave outf b) L W C.
  Proof.
    intros [[s c r] i o] L W C. destruct s. unfold back_leave, bwa, wwa, wa. cbn.
    destruct (ir_left r <? _); cbn; [|reflexivity].
    match goal with |- context [outf o ?sl] => destruct (outf o sl) as [o' stop] end. reflexivity.
  Qed.

  Lemma back_leave_rel : forall b1 b2 : bstT, BX b1 b2 -> BX (back_leave outf b1) (back_leave outf b2).
  Proof. intros b1 b2 H. destruct (BX_ex _ _ H) as (L & W & C & ->). rewrite back_leave_wa. apply BX_bwa. Qed.

  (** the whole call, from a state whose arrays have their lengths, not in LEN *)
  Lemma run_rel : forall fuel s L W C c r (ic : Ti) (oc : To), AL3 s -> AL3 (wa s L W C) -> is_mode s <> LEN ->
    BX (back_leave outf (back_loop inf outf fuel (mkB (mkW s c r) ic oc)))
       (back_leave outf (back_loop inf outf fuel (mkB (mkW (wa s L W C) c r) ic oc))).
  Proof.
    intros fuel s L W C c r ic oc A1 A2 NL. apply back_leave_rel. apply back_loop_rel.
    unfold BR. split; [exact (BX_bwa (mkB (mkW s c r) ic oc) L W C)|]. split; [exact A1|]. split; [exact A2|].
    intros X. exfalso. exact (NL X).
  Qed.

End BMLayer.

(* ------------------------------------------------------------------------ *)
(** ** the theorem *)
(* ------------------------------------------------------------------------ *)

Lemma entry_wa : forall s win L W C,
  iset_whave (iset_last (iset_mode (iset_window (iset_codes (iset_work (iset_lens s L) W) C) win) TYPE) 0) 0
  = wa (iset_whave (iset_last (iset_mode (iset_window s win) TYPE) 0) 0) L W C.
Proof. intros [] win L W C. reflexivity. Qed.

Lemma entry_AL3 : forall s win, AL3 s -> AL3 (iset_whave (iset_last (iset_mode (iset_window s win) TYPE) 0) 0).
Proof. intros [] win H. exact H. Qed.

Lemma entry_mode : forall s win, is_mode (iset_whave (iset_last (iset_mode (iset_window s win) TYPE) 0) 0) = TYPE.
Proof. intros [] win. reflexivity. Qed.

Lemma AL3_wa_intro : forall s L W C, arr_len L = 320 -> arr_len W = 288 -> arr_len C = 1444 -> AL3 (wa s L W C).
Proof. intros [] L W C H1 H2 H3. unfold AL3. cbn. split; [exact H1|]. split; [exact H2 | exact H3]. Qed.

Theorem inflateBack_m_arrays_free :
  forall {Ti To : Type} (inf : Ti -> Ti * list Z) (outf : To -> list Z -> To * bool)
         (ist : inflate_state) (L W C win : arr) (in_null : bool) (bytes : list Z) (ic : Ti) (oc : To) (in_n : Z),
    arr_len (is_lens ist) = 320 -> arr_len (is_work ist) = 288 -> arr_len (is_codes ist) = 1444 ->
    arr_len L = 320 -> arr_len W = 288 -> arr_len C = 1444 ->
    let r1 := inflateBack_m inf outf ist win in_null bytes ic oc in_n in
    let r2 := inflateBack_m inf outf (iset_codes (iset_work (iset_lens ist L) W) C) win in_null bytes ic oc in_n in
    ibr_rc r2 = ibr_rc r1 /\ ibr_win r2 = ibr_win r1 /\ ibr_ins r2 = ibr_ins r1 /\ ibr_outs r2 = ibr_outs r1.
Proof.
  intros Ti To inf outf ist L W C win in_null bytes ic oc in_n A1 A2 A3 A4 A5 A6. cbv zeta.
  unfold inflateBack_m. cbv beta zeta. cbn [ibr_rc ibr_win ibr_ins ibr_outs].
  rewrite entry_wa. rewrite wa_wsize.
  assert (NL : is_mode (iset_whave (iset_last (iset_mode (iset_window ist win) TYPE) 0) 0) <> LEN)
    by (rewrite entry_mode; unfold TYPE, LEN; discriminate).
  pose proof (entry_AL3 ist win (conj A1 (conj A2 A3))) as AS.
  match goal with |- context [back_loop inf outf ?n (mkB (mkW (wa ?S L W C) ?c ?r) ic oc)] =>
    pose proof (run_rel inf outf n S L W C c r ic oc AS (AL3_wa_intro S L W C A4 A5 A6) NL) as X end.
  destruct X as (Ei & Eo & Ec & Er & Es).
  split; [rewrite Er; reflexivity|]. split; [rewrite Es, wa_window; reflexivity|]. split; [exact Ei | exact Eo].
Qed.
