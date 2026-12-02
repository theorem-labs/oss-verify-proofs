(** * spec/zmodel/InfBackArrs2 — inflateBack's model does not read the state's lens / work / codes before it writes
      them, II: LEN, the arm that reads the tables (g-residue,           ;        's ARRAYS_FREE)

    In LEN the decoders read [codes] only inside a table [inflate_table] returned with [ret = 0] (InflateIeq's [TV]);
    the fixed tables are ROM.  [LV s1 s2]: both tables of [s1] are valid and, when one is dynamic, [s2]'s codes agree
    with [s1]'s below [is_next s1].  Under it, from [wa s1 L W C]:
    - the decodes of LEN's symbol and of the distance give the same answers ([back_lsym_am_wa], [back_dist_am_wa]);
    - the fast path gives the same record with the arrays put back ([back_fast_wa]), by InflateIeqFast's [okn]
      reading discipline for [dolen_bk] / [dodist_bk]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvKit
  InfBack InflateIeq InflateIeqKit InflateIeqArms1 InflateIeqArms2 InflateIeqFast InfBackArrs1.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Definition dyn (s : inflate_state) : Prop :=
  match is_lencode s, is_distcode s with
  | CDyn _, _ | _, CDyn _ => True
  | _, _ => False
  end.
Definition CAG (s1 s2 : inflate_state) : Prop :=
  forall i, 0 <= i < is_next s1 -> arr_get (is_codes s2) i = arr_get (is_codes s1) i.
Definition LV (s1 s2 : inflate_state) : Prop := TVL s1 /\ TVD s1 /\ (dyn s1 -> CAG s1 s2).

Lemma wa_codes : forall s L W C, is_codes (wa s L W C) = C.
Proof. intros s L W C. destruct s; reflexivity. Qed.
Lemma wa_lencode : forall s L W C, is_lencode (wa s L W C) = is_lencode s.
Proof. intros s L W C. destruct s; reflexivity. Qed.
Lemma wa_distcode : forall s L W C, is_distcode (wa s L W C) = is_distcode s.
Proof. intros s L W C. destruct s; reflexivity. Qed.

Lemma iterZ_ext : forall {A B} n (st1 st2 : A -> A + B) (d : A -> B) a,
  (forall a, st1 a = st2 a) -> iterZ n st1 d a = iterZ n st2 d a.
Proof.
  intros A B n st1 st2 d a H.
  destruct (Z.le_gt_cases n 0) as [Hn|Hn]; [rewrite !iterZ_le0 by lia; reflexivity|].
  rewrite <- (Z2Nat.id n) by lia. clear Hn. revert a.
  induction (Z.to_nat n) as [|k IH]; intros a; [rewrite !iterZ_le0 by lia; reflexivity|].
  rewrite !iterZ_step by lia. rewrite H. destruct (st2 a) as [a'|b]; [| reflexivity].
  replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia. apply IH.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** reads of a valid table agree *)
(* ------------------------------------------------------------------------ *)

Section Reads.
Variables (s1 : inflate_state) (L W C : arr).
Local Notation s2 := (wa s1 L W C).

Lemma CAG_wa : CAG s1 s2 -> forall i, 0 <= i < is_next s1 -> arr_get (is_codes s2) i = arr_get (is_codes s1) i.
Proof. intros H. exact H. Qed.

(** a pointer of [s1] that is dynamic makes [s1] dynamic *)
Lemma dyn_len : forall o, is_lencode s1 = CDyn o -> dyn s1.
Proof. intros o E. unfold dyn. rewrite E. exact I. Qed.
Lemma dyn_dist : forall o, is_distcode s1 = CDyn o -> dyn s1.
Proof. intros o E. unfold dyn. rewrite E. destruct (is_lencode s1); exact I. Qed.

Lemma root_rd : forall ty p rb, (p = is_lencode s1 \/ p = is_distcode s1) ->
  TV ty (is_codes s1) (is_next s1) p rb -> (dyn s1 -> CAG s1 s2) ->
  forall h, code_at s2 p (BITSv h rb) = code_at s1 p (BITSv h rb).
Proof.
  intros ty [o| |] rb Hp T D h; [| reflexivity | reflexivity].
  assert (CO : CAG s1 s2) by (apply D; destruct Hp as [E|E]; [exact (dyn_len o (eq_sym E)) | exact (dyn_dist o (eq_sym E))]).
  rewrite !code_at_cat. exact (TV_read1 ty (is_codes s1) (is_codes s2) (is_next s1) (CDyn o) rb T CO h).
Qed.

Lemma sub_rd : forall ty p rb, (p = is_lencode s1 \/ p = is_distcode s1) ->
  TV ty (is_codes s1) (is_next s1) p rb -> (dyn s1 -> CAG s1 s2) ->
  forall hq, let last := code_at s1 p (BITSv hq rb) in
  Z.land (code_op last) 240 = 0 -> (ty = DISTS \/ code_op last <> 0) ->
  forall h, code_at s2 p (code_val last + Z.shiftr (BITSv h (code_bits last + code_op last)) (code_bits last))
          = code_at s1 p (code_val last + Z.shiftr (BITSv h (code_bits last + code_op last)) (code_bits last)).
Proof.
  intros ty [o| |] rb Hp T D hq last L240 NZ h; [| reflexivity | reflexivity].
  assert (CO : CAG s1 s2) by (apply D; destruct Hp as [E|E]; [exact (dyn_len o (eq_sym E)) | exact (dyn_dist o (eq_sym E))]).
  subst last. rewrite !code_at_cat in *.
  exact (TV_read2 ty (is_codes s1) (is_codes s2) (is_next s1) (CDyn o) rb T CO hq L240 NZ h).
Qed.

(** the [okn] reading discipline at a root, for a dynamic or a fixed pointer *)
Lemma okn_root_any : forall ty fol p rb, (p = is_lencode s1 \/ p = is_distcode s1) ->
  TV ty (is_codes s1) (is_next s1) p rb -> (dyn s1 -> CAG s1 s2) ->
  (forall mb e, term_ok ty mb e = true -> ~ fol e) ->
  forall n h, okn s1 s2 fol p n (code_at s1 p (Z.land h (zmask rb))).
Proof.
  intros ty fol [o| |] rb Hp T D NF n h; [| apply okn_fixed; exact I | apply okn_fixed; exact I].
  assert (CO : CAG s1 s2) by (apply D; destruct Hp as [E|E]; [exact (dyn_len o (eq_sym E)) | exact (dyn_dist o (eq_sym E))]).
  exact (okn_root s1 s2 CO ty fol (CDyn o) rb T NF n h).
Qed.

Lemma read_root_any : forall ty p rb, (p = is_lencode s1 \/ p = is_distcode s1) ->
  TV ty (is_codes s1) (is_next s1) p rb -> (dyn s1 -> CAG s1 s2) ->
  forall h, code_at s2 p (Z.land h (zmask rb)) = code_at s1 p (Z.land h (zmask rb)).
Proof.
  intros ty [o| |] rb Hp T D h; [| reflexivity | reflexivity].
  assert (CO : CAG s1 s2) by (apply D; destruct Hp as [E|E]; [exact (dyn_len o (eq_sym E)) | exact (dyn_dist o (eq_sym E))]).
  exact (read_root s1 s2 CO ty (CDyn o) rb T h).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** the fast path *)
(* ------------------------------------------------------------------------ *)

Lemma dodist_bk_eq : forall k x here f, okn s1 s2 followD (is_distcode s1) k here ->
  dodist_bk k x s2 here f = dodist_bk k x s1 here f.
Proof.
  induction k as [|k IH]; intros x here f OK; [reflexivity|]. cbn [dodist_bk].
  destruct (negb (Z.land (code_op here) 16 =? 0)) eqn:E16; [reflexivity|].
  destruct (Z.land (code_op here) 64 =? 0) eqn:E64; [| reflexivity].
  apply Bool.negb_false_iff in E16. apply Z.eqb_eq in E16. apply Z.eqb_eq in E64.
  cbn [okn] in OK. specialize (OK (conj E16 E64) (f_hold (fdrop f (code_bits here)))). destruct OK as [EQ OK].
  rewrite wa_distcode, EQ. apply IH. exact OK.
Qed.

Lemma dolen_bk_eq : forall k x here f,
  (forall h, code_at s2 (is_distcode s1) (Z.land h (x_dmask x)) = code_at s1 (is_distcode s1) (Z.land h (x_dmask x))) ->
  (forall h, okn s1 s2 followD (is_distcode s1) 4 (code_at s1 (is_distcode s1) (Z.land h (x_dmask x)))) ->
  okn s1 s2 followL (is_lencode s1) k here ->
  dolen_bk k x s2 here f = dolen_bk k x s1 here f.
Proof.
  induction k as [|k IH]; intros x here f DR DO OK; [reflexivity|]. cbn [dolen_bk].
  destruct (code_op here =? 0) eqn:E0; [reflexivity|].
  destruct (negb (Z.land (code_op here) 16 =? 0)) eqn:E16.
  - cbv zeta. rewrite wa_distcode, DR. apply dodist_bk_eq. apply DO.
  - destruct (Z.land (code_op here) 64 =? 0) eqn:E64; [| reflexivity].
    apply Z.eqb_neq in E0. apply Bool.negb_false_iff in E16. apply Z.eqb_eq in E16. apply Z.eqb_eq in E64.
    cbn [okn] in OK. specialize (OK (conj E0 (conj E16 E64)) (f_hold (fdrop f (code_bits here)))). destruct OK as [EQ OK].
    rewrite wa_lencode, EQ. apply IH; assumption.
Qed.

Lemma fast_trip_bk_eq : forall x f, LV s1 s2 ->
  x_lmask x = zmask (is_lenbits s1) -> x_dmask x = zmask (is_distbits s1) ->
  fast_trip_bk x s2 f = fast_trip_bk x s1 f.
Proof.
  intros x f (TL & TD & D) Xl Xd. unfold fast_trip_bk.
  rewrite wa_lencode, Xl.
  rewrite (read_root_any LENS (is_lencode s1) (is_lenbits s1) (or_introl eq_refl) TL D).
  apply dolen_bk_eq.
  - intros h. rewrite Xd. exact (read_root_any DISTS (is_distcode s1) (is_distbits s1) (or_intror eq_refl) TD D h).
  - intros h. rewrite Xd. exact (okn_root_any DISTS followD (is_distcode s1) (is_distbits s1) (or_intror eq_refl) TD D
                                    term_DISTS_nofollow 4 h).
  - exact (okn_root_any LENS followL (is_lencode s1) (is_lenbits s1) (or_introl eq_refl) TL D term_LENS_nofollow 4 _).
Qed.
End Reads.

Lemma inflate_fast_bk_wa : forall s L W C c r, LV s (wa s L W C) ->
  inflate_fast_bk (mkW (wa s L W C) c r) = wwa (inflate_fast_bk (mkW s c r)) L W C.
Proof.
  intros s L W C c r HV. unfold inflate_fast_bk. cbn [w_s w_c w_r].
  replace (is_wsize (wa s L W C)) with (is_wsize s) by (destruct s; reflexivity).
  replace (is_whave (wa s L W C)) with (is_whave s) by (destruct s; reflexivity).
  replace (is_wnext (wa s L W C)) with (is_wnext s) by (destruct s; reflexivity).
  replace (is_window (wa s L W C)) with (is_window s) by (destruct s; reflexivity).
  replace (is_lenbits (wa s L W C)) with (is_lenbits s) by (destruct s; reflexivity).
  replace (is_distbits (wa s L W C)) with (is_distbits s) by (destruct s; reflexivity).
  replace (is_sane (wa s L W C)) with (is_sane s) by (destruct s; reflexivity).
  replace (is_hold (wa s L W C)) with (is_hold s) by (destruct s; reflexivity).
  replace (is_bits (wa s L W C)) with (is_bits s) by (destruct s; reflexivity).
  cbv zeta.
  lazymatch goal with |- context [iterZ ?n ?st2 ?d ?a] =>
    lazymatch st2 with context [wa] =>
      erewrite (iterZ_ext n st2 _ d a)
        by (intros f; cbv beta; rewrite (fast_trip_bk_eq s L W C _ f HV); reflexivity)
    end
  end.
  destruct (iterZ _ _ _ _) as [f mm]. unfold wwa, wa. cbn [w_s w_c w_r].
  destruct mm as [[mode [msg|]]|]; destruct s; reflexivity.
Qed.

Lemma back_fast_wa : forall w L W C, LV (w_s w) (wa (w_s w) L W C) ->
  back_fast (wwa w L W C) = wwa (back_fast w) L W C.
Proof.
  intros [s c r] L W C HV. cbn [w_s] in HV. unfold back_fast. cbn [wwa w_s w_c w_r].
  set (s' := iset_bits (iset_hold s (ir_hold r)) (ir_bits r)).
  assert (E1 : iset_bits (iset_hold (wa s L W C) (ir_hold r)) (ir_bits r) = wa s' L W C) by (subst s'; destruct s; reflexivity).
  rewrite E1.
  assert (HV' : LV s' (wa s' L W C)).
  { subst s'. destruct s. exact HV. }
  (* zlib 1.4 (            ,           ): back_fast no longer updates whave, so the state goes to inflate_fast_bk as
     it is (1.3.1's proof stepped through that update here) *)
  replace (is_window (wa s' L W C)) with (is_window s') by (destruct s'; reflexivity).
  replace (is_wsize (wa s' L W C)) with (is_wsize s') by (destruct s'; reflexivity).
  rewrite inflate_fast_bk_wa by exact HV'.
  destruct (inflate_fast_bk _) as [s3 c3 r3]. unfold wwa. cbn [w_s w_c w_r].
  destruct s3; reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** LEN's symbol and the distance, one decode at a time *)
(* ------------------------------------------------------------------------ *)

(** a decode in lock step: the left run's state [s2], the right run's [s1], given the reads agree *)
Ltac dc2 hc :=
  lazymatch goal with |- ?A = ?B =>
    match A with context [DECODE_k ?k ?p ?ix ?nd (mkW ?s2 ?c ?r)] =>
    match B with context [DECODE_k k p ix nd (mkW ?s1 c r)] =>
      let HC := fresh "HC" in
      assert (HC : forall h, code_at s2 p (ix h) = code_at s1 p (ix h)); [hc | ];
      let E := fresh "E" in let K := fresh "K" in
      destruct (DECODE_k_par k p ix nd s1 s2 c c r eq_refl HC) as [E K]; rewrite E; clear E HC;
      destruct (DECODE_k k p ix nd (mkW s1 c r)) as [?here ?w|?w|?rc ?w];
      [destruct K as (?hq & ?r' & ?Hhere & -> & _) | destruct K as (?r' & -> & _) | destruct K as (?r' & -> & _)];
      cbn [reput]
    end end
  end.

Ltac closeup := repeat match goal with |- context [if ?b then _ else _] => destruct b; wred end; reflexivity.

Lemma back_lsym_am_wa : forall s c r L W C, TVL s -> (dyn s -> CAG s (wa s L W C)) ->
  back_lsym_am (mkW (wa s L W C) c r) = amap L W C (back_lsym_am (mkW s c r)).
Proof.
  intros s c r L W C TL D. unfold back_lsym_am, amap, wwa. unfold wa at 1. wred.
  dc2 ltac:(exact (root_rd s L W C LENS (is_lencode s) (is_lenbits s) (or_introl eq_refl) TL D)); wred;
    [| unfold wa; wred; reflexivity | unfold wa; wred; reflexivity].
  destruct (negb (code_op here =? 0) && (Z.land (code_op here) 240 =? 0)) eqn:EL; wred.
  - apply andb_prop in EL. destruct EL as [NZ L240]. apply Bool.negb_true_iff in NZ. apply Z.eqb_neq in NZ.
    apply Z.eqb_eq in L240. subst here.
    dc2 ltac:(intros h; exact (sub_rd s L W C LENS (is_lencode s) (is_lenbits s) (or_introl eq_refl) TL D hq L240
                                 (or_intror NZ) h)); wred; unfold wa; wred; reflexivity.
  - unfold wa; wred; reflexivity.
Qed.

Lemma back_extra_am_wa : forall (add : inflate_state -> Z -> inflate_state) s c r L W C,
  (forall s0 v, add (wa s0 L W C) v = wa (add s0 v) L W C) ->
  back_extra_am add (mkW (wa s L W C) c r) = amap L W C (back_extra_am add (mkW s c r)).
Proof.
  intros add s c r L W C HA. dst s. unfold back_extra_am, amap, wwa. unfold wa at 1. wred.
  destruct (f_extra =? 0); wred; [reflexivity|].
  nb2; wred; [| reflexivity | reflexivity].
  rewrite <- HA. reflexivity.
Qed.

(** NEEDBITS / an [if], in lock step, until both runs end *)
Ltac drive := repeat (first [ progress nb2 | match goal with |- context [if ?b then _ else _] => destruct b end ]; wred);
              try reflexivity.

Lemma back_dist_am_wa : forall op s c r L W C, TVD s -> (dyn s -> CAG s (wa s L W C)) ->
  back_dist_am op (mkW (wa s L W C) c r) = amap L W C (back_dist_am op (mkW s c r)).
Proof.
  intros op s c r L W C TD D.
  pose proof (root_rd s L W C DISTS (is_distcode s) (is_distbits s) (or_intror eq_refl) TD D) as HR.
  pose proof (fun hq L240 => sub_rd s L W C DISTS (is_distcode s) (is_distbits s) (or_intror eq_refl) TD D hq L240
                               (or_introl eq_refl)) as HS.
  clear TD D. dst s. unfold back_dist_am, back_extra_am, amap, wwa. unfold wa at 1. wred.
  destruct (Z.land op 15 =? 0); wred.
  2:{ nb2; wred; [| reflexivity | reflexivity].
      dc2 ltac:(exact HR); wred; [| reflexivity | reflexivity].
      destruct (Z.land (code_op here) 240 =? 0) eqn:EL; wred.
      - apply Z.eqb_eq in EL. subst here.
        dc2 ltac:(exact (HS hq EL)); wred; [drive | reflexivity | reflexivity].
      - drive. }
  dc2 ltac:(exact HR); wred; [| reflexivity | reflexivity].
  destruct (Z.land (code_op here) 240 =? 0) eqn:EL; wred.
  - apply Z.eqb_eq in EL. subst here.
    dc2 ltac:(exact (HS hq EL)); wred; [drive | reflexivity | reflexivity].
  - drive.
Qed.
