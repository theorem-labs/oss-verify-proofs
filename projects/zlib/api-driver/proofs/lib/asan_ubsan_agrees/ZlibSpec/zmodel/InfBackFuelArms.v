(** * spec/zmodel/InfBackFuelArms — every step of inflateBack's loop that goes on keeps [FI] and lowers [MU]
    (g-residue,           ;        's BK_FUEL)

    Over any in() callback that serves from a pending count ([HIN], InfBackFuelBM): the BM combinators ([BPX_bind],
    [BPX_mod], [PULL_fuel], [ROOM_fuel], [bwhile_fuel]), each helper lifted through [lift_k_fuel], the four arms
    (TYPE, STORED, TABLE with CODELENS's loop, LEN fast and slow) and [back_step_fuel_gen]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvKit
  InflateInvTbl InfBack InfBackClinv InfBackArrs5 InfBackFuelFast InfBackFuelFastB InfBackFuelBM InfBackFuelOps
  InfBackFuelRun InfBackFuelHelp InfBackFuelLen InfBackFuelTab InfBackFuelTab2.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** a helper's answer in [HP] form *)
Lemma HP_of : forall {A} (strict : bool) w (a : ares A) (R : A -> iw -> Prop),
  hpost (fun x w' => IW w' /\ ir_have (w_r w') <= ir_have (w_r w)
                     /\ (if strict then muw w' < muw w else muw w' <= muw w) /\ R x w') a ->
  HP strict w a /\ match a with ARun x w' => R x w' | _ => True end.
Proof.
  intros A strict w [x w'|w'|rc w'] R H; cbn [hpost HP] in *; [| split; exact I | split; exact I].
  destruct H as (H1 & H2 & H3 & H4). split; [split; [exact H1 | split; assumption] | exact H4].
Qed.

(** ROOM's flush *)
Lemma IW_room : forall w, IW w -> ir_left (w_r w) = 0 ->
  IW (mkW (iset_whave (w_s w) (is_wsize (w_s w))) (w_c w) (irset_left (irset_put (w_r w) 0) (is_wsize (w_s w))))
  /\ muw (mkW (iset_whave (w_s w) (is_wsize (w_s w))) (w_c w) (irset_left (irset_put (w_r w) 0) (is_wsize (w_s w))))
     = muw w
  /\ 1 <= is_wsize (w_s w).
Proof.
  intros [s c r] H L. destruct (IW_parts s c r H) as (HR & HI & HS & HW & HB). cbn [w_s w_c w_r] in *.
  pose proof HW as (W1 & W2 & W3 & W4 & W5 & W6 & W7).
  split; [| split; [reflexivity | lia]].
  apply (IW_mk (ir_next r + ir_have r)); [exact HR | exact HI | exact HS | | exact HB].
  unfold IWW. cbn [is_sane is_wsize is_whave is_wnext iset_whave ir_put ir_left irset_left irset_put]. lia.
Qed.

(** an [iterZ] loop with a fuel-indexed invariant *)
Lemma iterZ_inv_idx : forall {A B} (P : Z -> A -> Prop) (Q : B -> Prop) n (step : A -> A + B) (dflt : A -> B) a,
  P n a -> (forall k a, 0 < k -> P k a -> match step a with inl a' => P (k - 1) a' | inr b => Q b end) ->
  (forall k a, k <= 0 -> P k a -> Q (dflt a)) -> Q (iterZ n step dflt a).
Proof.
  intros A B P Q n step dflt a Ha HS HD.
  remember (Z.to_nat n) as m eqn:Em. revert n a Ha Em. induction m as [|m IH]; intros n a Ha Em.
  - rewrite iterZ_le0 by lia. exact (HD n a ltac:(lia) Ha).
  - rewrite iterZ_step by lia. specialize (HS n a ltac:(lia) Ha). destruct (step a) as [a'|b]; [| exact HS].
    apply (IH (n - 1) a' HS). lia.
Qed.

(** CODELENS's loop is over: the code-length table, and the lengths all read unless the mode is BAD *)
Definition CLQw (w : iw) : Prop :=
  bk_clinv (w_s w) /\ (is_mode (w_s w) = TABLE \/ is_mode (w_s w) = BAD)
  /\ (is_mode (w_s w) = TABLE -> is_nlen (w_s w) + is_ndist (w_s w) <= is_have (w_s w)).

Lemma bbind_bgets : forall {Ti To A B} (f : iw -> A) (k : A -> @BM Ti To B) b, bbind (bgets f) k b = k (f (b_w b)) b.
Proof. reflexivity. Qed.

Section Arms.
  Context {Ti To : Type}.
  Variable inf : Ti -> Ti * list Z.
  Variable outf : To -> list Z -> To * bool.
  Variable pend : Ti -> Z.
  Variable PI : Ti -> Prop.
  Hypothesis HIN : forall i, PI i -> 0 <= pend i /\
    PI (fst (inf i)) /\ (snd (inf i) = [] \/
                         (pend (fst (inf i)) + zlength (snd (inf i)) = pend i
                          /\ Forall (fun v => 0 <= v < 256) (snd (inf i)))).

  Local Notation bstT := (@bst Ti To).
  Local Notation FIb := (FI pend PI).
  Local Notation MUb := (MU pend).
  Local Notation BPXb := (BPX pend PI).

  Lemma BPX_mono : forall {A} (s1 s2 : bool) (P1 P2 : A -> bstT -> Prop) b r,
    (s2 = true -> s1 = true) -> (forall x b', P1 x b' -> P2 x b') -> BPXb s1 P1 b r -> BPXb s2 P2 b r.
  Proof.
    intros A s1 s2 P1 P2 b [x b'|b'] S H; cbn [BPX]; [| tauto].
    intros (F & M & P). split; [exact F|]. split; [| exact (H x b' P)].
    destruct s1, s2; try lia; discriminate (S eq_refl).
  Qed.

  Lemma BPX_bind : forall {A B} (s1 s2 : bool) (m : @BM Ti To A) (k : A -> @BM Ti To B)
                     (P : A -> bstT -> Prop) (Q : B -> bstT -> Prop) b,
    BPXb s1 P b (m b) -> (forall x b', FIb b' -> P x b' -> BPXb s2 Q b' (k x b')) -> BPXb (s1 || s2) Q b (bbind m k b).
  Proof.
    intros A B s1 s2 m k P Q b H K. unfold bbind. destruct (m b) as [x b'|b']; cbn [BPX] in H |- *; [| exact I].
    destruct H as (F1 & M1 & P1). specialize (K x b' F1 P1).
    destruct (k x b') as [y b''|b'']; cbn [BPX] in K |- *; [| exact I].
    destruct K as (F2 & M2 & Q2). split; [exact F2|]. split; [| exact Q2].
    destruct s1, s2; cbn [orb]; lia.
  Qed.

  Lemma BPX_ret : forall {A} (a : A) (P : A -> bstT -> Prop) b, FIb b -> P a b -> BPXb false P b (bret a b).
  Proof. intros A a P b F H. unfold bret. cbn [BPX]. split; [exact F|]. split; [lia | exact H]. Qed.

  Lemma BPX_mod : forall (strict : bool) f (P : unit -> bstT -> Prop) b, FIb b -> IW (f (b_w b)) ->
    ir_have (w_r (f (b_w b))) <= ir_have (w_r (b_w b)) ->
    (if strict then muw (f (b_w b)) < muw (b_w b) else muw (f (b_w b)) <= muw (b_w b)) ->
    P tt (bset_w b (f (b_w b))) -> BPXb strict P b (bmod f b).
  Proof.
    intros strict f P b (Fw & Fp & Fi) Iw Hh Hm HP. unfold bmod. cbn [BPX].
    split; [unfold FI; cbn [b_w b_i bset_w]; split; [exact Iw|]; split; [lia | exact Fi]|].
    split; [rewrite !MU_muw; cbn [b_w b_i bset_w]; destruct strict; lia | exact HP].
  Qed.

  Lemma BPX_leave : forall {A} (s : bool) rc (P : A -> bstT -> Prop) b, BPXb s P b (@bleave Ti To A rc b).
  Proof. intros. unfold bleave. cbn [BPX]. exact I. Qed.

  Lemma PULL_fuel : forall b : bstT, FIb b -> BPXb false (fun _ b' => w_s (b_w b') = w_s (b_w b)) b (PULL inf b).
  Proof.
    intros b Fb. unfold PULL. cbv zeta. destruct (ir_have (w_r (b_w b)) =? 0).
    - pose proof (refill_FI inf pend PI HIN b Fb) as RF.
      destruct (inf (b_i b)) as [i' bytes] eqn:EI. cbn [fst snd] in RF.
      destruct bytes as [|y ys]; cbn [BPX]; [exact I|].
      destruct (RF ltac:(discriminate)) as [F' M']. split; [exact F'|]. split; [lia | reflexivity].
    - cbn [BPX]. split; [exact Fb|]. split; [lia | reflexivity].
  Qed.

  Lemma ROOM_fuel : forall b : bstT, FIb b ->
    BPXb false (fun _ b' => is_mode (w_s (b_w b')) = is_mode (w_s (b_w b))
                            /\ is_length (w_s (b_w b')) = is_length (w_s (b_w b)) /\ 1 <= ir_left (w_r (b_w b'))) b
         (ROOM outf b).
  Proof.
    intros [w i o] Fb. pose proof Fb as (Fw & Fp & Fi). cbn [b_w b_i b_o] in Fw, Fp, Fi |- *.
    unfold ROOM. cbv zeta. cbn [b_w b_i b_o].
    destruct (Z.eqb_spec (ir_left (w_r w)) 0) as [L0|L0].
    - destruct (IW_room w Fw L0) as (IR & MR & W1).
      match goal with |- context [outf ?o ?l] => destruct (outf o l) as [o' stop] end.
      destruct stop; cbn [BPX]; [exact I|].
      split; [unfold FI; cbn [b_w b_i]; split; [exact IR|]; split; [cbn; lia | exact Fi]|].
      split; [rewrite !MU_muw; cbn [b_w b_i]; rewrite MR; lia|].
      cbn [b_w w_s w_r is_mode is_length iset_whave ir_left irset_left irset_put].
      split; [reflexivity|]. split; [reflexivity | exact W1].
    - destruct w as [s c r]. destruct (IW_parts s c r Fw) as (_ & _ & _ & (_ & _ & _ & _ & _ & W6 & _) & _).
      cbn [BPX]. split; [exact Fb|]. split; [lia|]. cbn [b_w w_r w_s] in *. split; [reflexivity|].
      split; [reflexivity | lia].
  Qed.

  Lemma bwhile_fuel : forall fuel cond (body : @BM Ti To unit) (J : bstT -> Prop) b,
    J b -> FIb b -> (forall b1, J b1 -> FIb b1 -> cond (b_w b1) = true -> BPXb false (fun _ b' => J b') b1 (body b1)) ->
    BPXb false (fun _ b' => J b') b (bwhile fuel cond body b).
  Proof.
    intros fuel cond body J b Jb Fb HB. unfold bwhile.
    apply (iterZ_inv (fun b1 => J b1 /\ FIb b1 /\ MUb b1 <= MUb b) (fun r => BPXb false (fun _ b' => J b') b r)).
    - split; [exact Jb|]. split; [exact Fb | lia].
    - intros b1 (J1 & F1 & M1). cbv beta. destruct (cond (b_w b1)) eqn:C.
      + specialize (HB b1 J1 F1 C). destruct (body b1) as [u b2|b2]; cbn [BPX] in HB |- *; [| exact I].
        destruct HB as (F2 & M2 & J2). split; [exact J2|]. split; [exact F2 | lia].
      + cbn [BPX]. split; [exact F1|]. split; [exact M1 | exact J1].
    - intros b1 (J1 & F1 & M1). cbn [BPX]. split; [exact F1|]. split; [exact M1 | exact J1].
  Qed.

  (** a helper, lifted *)
  Lemma lift_fuel : forall {A} (a : AM A) (Q : iw -> Prop) (R : inflate_state -> A -> iw -> Prop) (strict : bool),
    (forall w, IW w -> Q w -> hpost (fun x w' => IW w' /\ ir_have (w_r w') <= ir_have (w_r w)
                                   /\ (if strict then muw w' < muw w else muw w' <= muw w) /\ R (w_s w) x w') (a w)) ->
    (forall w bs, Q w -> Q (refill w bs)) ->
    forall b : bstT, FIb b -> Q (b_w b) -> BPXb strict (fun x b' => R (w_s (b_w b)) x (b_w b')) b (lift inf a b).
  Proof.
    intros A a Q R strict H HQ b Fb Qb. unfold lift.
    apply (lift_k_fuel inf pend PI HIN a Q R strict); [| exact HQ | exact Fb | exact Qb].
    intros w Iw Qw. apply HP_of. exact (H w Iw Qw).
  Qed.

  Lemma Q_mode : forall m w bs, is_mode (w_s w) = m -> is_mode (w_s (refill w bs)) = m.
  Proof. intros m w bs E. rewrite w_s_refill. exact E. Qed.

  (* ---------------------------------------------------------------------- *)
  (** ** TYPE and STORED *)
  (* ---------------------------------------------------------------------- *)

  Lemma TYPE_fuel : forall b : bstT, FIb b -> is_mode (w_s (b_w b)) = TYPE ->
    BPXb true (fun _ _ => True) b (bseq (lift inf back_type_am) (bret true) b).
  Proof.
    intros b Fb HM. unfold bseq.
    eapply BPX_mono; [| | apply (BPX_bind true false _ _ (fun _ _ => True) (fun _ _ => True))];
      [reflexivity | tauto | |].
    - eapply BPX_mono; [| | apply (lift_fuel back_type_am (fun w => is_mode (w_s w) = TYPE) (fun _ _ _ => True) true)];
        [tauto | tauto | | apply Q_mode | exact Fb | exact HM].
      intros w Iw Qw. eapply hpost_mono; [exact (type_fuel w Iw Qw)|]. intros x w' (A1 & A2 & A3).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3 | exact I].
    - intros x b' F' _. apply BPX_ret; [exact F' | exact I].
  Qed.

  Lemma STORED_fuel : forall b : bstT, FIb b -> is_mode (w_s (b_w b)) = STORED ->
    BPXb true (fun _ _ => True) b (back_STORED inf outf b).
  Proof.
    intros b Fb HM. unfold back_STORED.
    eapply BPX_mono; [| | apply (BPX_bind true false _ _
      (fun ok b' => (ok = true -> is_mode (w_s (b_w b')) = STORED /\ 0 <= is_length (w_s (b_w b')) <= 65535)
                    /\ (ok = false -> is_mode (w_s (b_w b')) = BAD)) (fun _ _ => True))]; [reflexivity | tauto | |].
    - apply (lift_fuel back_stored_am (fun w => is_mode (w_s w) = STORED)
               (fun _ ok w' => (ok = true -> is_mode (w_s w') = STORED /\ 0 <= is_length (w_s w') <= 65535)
                               /\ (ok = false -> is_mode (w_s w') = BAD)) true); [| apply Q_mode | exact Fb | exact HM].
      intros w Iw Qw. eapply hpost_mono; [exact (stored_fuel w Iw Qw)|]. intros x w' (A1 & A2 & A3 & A4 & A5).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3 | split; [exact A4 | exact A5]].
    - intros ok b1 F1 (P1 & P2). destruct ok; [| apply BPX_ret; [exact F1 | exact I]].
      destruct (P1 eq_refl) as (M1 & L1).
      set (J := fun b2 : bstT => is_mode (w_s (b_w b2)) = STORED /\ 0 <= is_length (w_s (b_w b2)) < 2 ^ 31).
      unfold bseq.
      eapply BPX_mono; [| | apply (BPX_bind false false _ _ (fun _ b2 => J b2) (fun _ _ => True))];
        [tauto | tauto | |].
      + apply bwhile_fuel; [unfold J; split; [exact M1 | change (2 ^ 31) with 2147483648; lia] | exact F1 |].
        intros b2 J2 F2 _. pose proof J2 as (M2 & L2).
        eapply BPX_mono; [| | apply (BPX_bind false false _ _ (fun _ b3 => w_s (b_w b3) = w_s (b_w b2))
                                       (fun _ b' => J b'))];
          [tauto | tauto | apply PULL_fuel; exact F2 |].
        intros [] b3 F3 E3.
        eapply BPX_mono; [| | apply (BPX_bind false false _ _
          (fun _ b4 => is_mode (w_s (b_w b4)) = is_mode (w_s (b_w b3))
                       /\ is_length (w_s (b_w b4)) = is_length (w_s (b_w b3)) /\ 1 <= ir_left (w_r (b_w b4)))
          (fun _ b' => J b'))];
          [tauto | tauto | apply ROOM_fuel; exact F3 |].
        intros [] b4 F4 (M4 & L4 & _).
        rewrite E3 in M4, L4. rewrite M2 in M4. rewrite <- L4 in L2.
        destruct (IW_stored_copy (b_w b4) (proj1 F4) L2) as (S1 & S2 & S3 & S4 & S5).
        apply BPX_mod; [exact F4 | exact S1 | exact S2 | exact S3 |].
        unfold J. cbn [b_w bset_w]. rewrite S4, M4. split; [reflexivity | exact S5].
      + intros [] b2 F2 J2. pose proof J2 as (M2 & L2).
        destruct (IW_setTYPE (b_w b2) (proj1 F2) ltac:(rewrite M2; mode_tac) ltac:(rewrite M2; mode_tac))
          as (T1 & T2 & T3).
        apply BPX_mod; [exact F2 | exact T1 | lia | cbv iota; lia | exact I].
  Qed.

  (* ---------------------------------------------------------------------- *)
  (** ** TABLE, with CODELENS's loop *)
  (* ---------------------------------------------------------------------- *)

  Lemma codelens_loop_fuel : forall b : bstT, FIb b -> bk_clinv (w_s (b_w b)) -> is_mode (w_s (b_w b)) = TABLE ->
    is_have (w_s (b_w b)) = 0 -> BPXb false (fun _ b' => CLQw (b_w b')) b (back_codelens inf b).
  Proof.
    intros b Fb CL HM H0. unfold back_codelens.
    apply (iterZ_inv_idx (fun k b1 => FIb b1 /\ MUb b1 <= MUb b /\ bk_clinv (w_s (b_w b1))
                                      /\ is_mode (w_s (b_w b1)) = TABLE /\ 316 - is_have (w_s (b_w b1)) < k)
                         (fun r => BPXb false (fun _ b' => CLQw (b_w b')) b r)).
    - split; [exact Fb|]. split; [lia|]. split; [exact CL|]. split; [exact HM | lia].
    - intros k b1 Hk (F1 & M1 & C1 & T1 & K1). cbv beta zeta.
      destruct (Z.ltb_spec (is_have (w_s (b_w b1))) (is_nlen (w_s (b_w b1)) + is_ndist (w_s (b_w b1)))) as [LT|GE].
      + pose proof (lift_fuel codelens_body
           (fun w => is_mode (w_s w) = TABLE /\ bk_clinv (w_s w) /\ is_have (w_s w) < is_nlen (w_s w) + is_ndist (w_s w))
           (fun s0 ok w' => bk_clinv (w_s w') /\ (is_mode (w_s w') = TABLE \/ is_mode (w_s w') = BAD)
                            /\ (ok = true -> is_mode (w_s w') = TABLE /\ is_have s0 + 1 <= is_have (w_s w'))
                            /\ (ok = false -> is_mode (w_s w') = BAD)) false) as LF.
        specialize (LF ltac:(intros w Iw (Ta & Ca & La); eapply hpost_mono; [exact (codelens_fuel w Iw Ta Ca La)|];
                             intros x w' (A1 & A2 & A3 & A4 & A5 & A6 & A7);
                             split; [exact A1|]; split; [exact A2|]; split; [exact A3|];
                             split; [exact A4|]; split; [exact A5|]; split; [exact A6 | exact A7])
                       ltac:(intros w bs Qw; cbv beta in *; rewrite w_s_refill; exact Qw) b1 F1 (conj T1 (conj C1 LT))).
        destruct (lift inf codelens_body b1) as [[|] b2|b2]; cbn [BPX] in LF |- *; [| | exact I].
        * destruct LF as (F2 & M2 & C2 & D2 & E2 & _). destruct (E2 eq_refl) as (T2 & H2).
          split; [exact F2|]. split; [lia|]. split; [exact C2|]. split; [exact T2 | lia].
        * destruct LF as (F2 & M2 & C2 & D2 & _ & E2). split; [exact F2|]. split; [lia|].
          unfold CLQw. split; [exact C2|]. rewrite (E2 eq_refl).
          split; [right; reflexivity | intros X; unfold BAD, TABLE in X; lia].
      + cbn [BPX]. split; [exact F1|]. split; [exact M1|]. unfold CLQw. split; [exact C1|].
        split; [left; exact T1 | intros _; lia].
    - intros k b1 Hk (F1 & M1 & C1 & T1 & K1). cbn [BPX]. split; [exact F1|]. split; [exact M1|].
      unfold CLQw. split; [exact C1|]. split; [left; exact T1|]. intros _.
      destruct C1 as (HNL & HND & HH & _). lia.
  Qed.

  Lemma TABLE_fuel : forall b : bstT, FIb b -> is_mode (w_s (b_w b)) = TABLE ->
    BPXb true (fun _ _ => True) b (back_TABLE inf b).
  Proof.
    intros b Fb HM. unfold back_TABLE.
    eapply BPX_mono; [| | apply (BPX_bind true false _ _
       (fun ok b' => ok = true -> bk_clinv (w_s (b_w b')) /\ is_mode (w_s (b_w b')) = TABLE /\ is_have (w_s (b_w b')) = 0)
       (fun _ _ => True))]; [reflexivity | tauto | |].
    - apply (lift_fuel back_table_am (fun w => is_mode (w_s w) = TABLE)
               (fun _ ok w' => ok = true -> bk_clinv (w_s w') /\ is_mode (w_s w') = TABLE /\ is_have (w_s w') = 0) true);
        [| apply Q_mode | exact Fb | exact HM].
      intros w Iw Qw. eapply hpost_mono; [exact (table_fuel w Iw Qw)|]. intros x w' (A1 & A2 & A3 & A4).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3 | exact A4].
    - intros ok b1 F1 P1. destruct ok; [| apply BPX_ret; [exact F1 | exact I]].
      destruct (P1 eq_refl) as (C1 & T1 & H1). unfold bseq.
      eapply BPX_mono; [| | apply (BPX_bind false false _ _ (fun _ b2 => CLQw (b_w b2)) (fun _ _ => True))];
        [tauto | tauto | apply codelens_loop_fuel; assumption |].
      intros [] b2 F2 Q2.
      eapply BPX_mono; [| | apply (lift_fuel back_tables_am CLQw (fun _ _ _ => True) false)];
        [tauto | tauto | | | exact F2 | exact Q2].
      + intros w Iw (C & M & V). eapply hpost_mono; [exact (tables_fuel w Iw C M V)|].
        intros x w' (A1 & A2 & A3). split; [exact A1|]. split; [exact A2|]. split; [exact A3 | exact I].
      + intros w bs Qw. unfold CLQw in *. rewrite w_s_refill. exact Qw.
  Qed.

  (* ---------------------------------------------------------------------- *)
  (** ** LEN *)
  (* ---------------------------------------------------------------------- *)

  Definition LJ (b : bstT) : Prop := is_mode (w_s (b_w b)) = LEN /\ 0 <= is_length (w_s (b_w b)) < 2 ^ 31.

  Lemma trip_fuel : forall b : bstT, LJ b -> FIb b ->
    BPXb false (fun _ b' => LJ b') b (bseq (ROOM outf) (bmod match_copy_trip) b).
  Proof.
    intros b J3 F3. pose proof J3 as (M3 & L3). unfold bseq.
    eapply BPX_mono; [| | apply (BPX_bind false false _ _
      (fun _ b4 => is_mode (w_s (b_w b4)) = is_mode (w_s (b_w b))
                   /\ is_length (w_s (b_w b4)) = is_length (w_s (b_w b)) /\ 1 <= ir_left (w_r (b_w b4)))
      (fun _ b' => LJ b'))]; [tauto | tauto | apply ROOM_fuel; exact F3 |].
    intros [] b4 F4 (M4 & L4 & _). rewrite M3 in M4. rewrite <- L4 in L3.
    destruct (IW_match_copy_trip (b_w b4) (proj1 F4) L3) as (S1 & S2 & S3 & S4 & S5).
    apply BPX_mod; [exact F4 | exact S1 | lia | cbv iota; lia |].
    unfold LJ. cbn [b_w bset_w]. rewrite S4, M4. split; [reflexivity | exact S5].
  Qed.

  Lemma LEN_fuel : forall b : bstT, FIb b -> is_mode (w_s (b_w b)) = LEN ->
    BPXb true (fun _ _ => True) b (back_LEN inf outf b).
  Proof.
    intros b Fb HM. unfold back_LEN. rewrite bbind_bgets. cbv beta.
    destruct ((6 <=? ir_have (w_r (b_w b))) && (258 <=? ir_left (w_r (b_w b)))) eqn:FC.
    { apply andb_prop in FC as [F6 F258]. apply Z.leb_le in F6. apply Z.leb_le in F258.
      destruct (IW_back_fast (b_w b) (proj1 Fb) HM F6 F258) as (A1 & A2 & A3).
      apply BPX_mod; [exact Fb | exact A1 | exact A2 | exact A3 | exact I]. }
    eapply BPX_mono; [| | apply (BPX_bind true false _ _
        (fun _ b1 => is_mode (w_s (b_w b1)) = LEN /\ 0 <= is_length (w_s (b_w b1)) < 2 ^ 16) (fun _ _ => True))];
      [reflexivity | tauto | |].
    { apply (lift_fuel back_lsym_am (fun w => is_mode (w_s w) = LEN)
               (fun _ _ w' => is_mode (w_s w') = LEN /\ 0 <= is_length (w_s w') < 2 ^ 16) true);
        [| apply Q_mode | exact Fb | exact HM].
      intros w Iw Qw. eapply hpost_mono; [exact (lsym_fuel w Iw Qw)|]. intros x w' (A1 & A2 & A3 & A4 & A5).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3 | split; [exact A4 | exact A5]]. }
    intros here b1 F1 (M1 & L1). cbv beta zeta.
    destruct (code_op here =? 0).
    { eapply BPX_mono; [| | apply (BPX_bind false false _ _ (fun _ b2 => 1 <= ir_left (w_r (b_w b2))) (fun _ _ => True))];
        [tauto | tauto | |].
      - eapply BPX_mono; [| | apply ROOM_fuel; exact F1]; [tauto | intros _ b2 (_ & _ & H2); exact H2].
      - intros [] b2 F2 L2. rewrite bbind_bgets. cbv beta.
        destruct (IW_put_byte (b_w b2) (is_length (w_s (b_w b2))) (proj1 F2) L2) as (P1 & P2 & P3 & P4).
        apply BPX_mod; [exact F2 | exact P1 | lia | cbv iota; lia | exact I]. }
    destruct (negb (Z.land (code_op here) 32 =? 0)).
    { destruct (IW_setTYPE (b_w b1) (proj1 F1) ltac:(rewrite M1; mode_tac) ltac:(rewrite M1; mode_tac))
        as (T1 & T2 & T3).
      apply BPX_mod; [exact F1 | exact T1 | lia | cbv iota; lia | exact I]. }
    destruct (negb (Z.land (code_op here) 64 =? 0)).
    { eapply BPX_mono; [| | apply (lift_fuel (go_bad MSG_invalid_literal_length_code) (fun _ => True)
                                     (fun _ _ _ => True) false)]; [tauto | tauto | | | exact F1 | exact I].
      - intros w Iw _. eapply hpost_mono; [exact (go_bad_fuel _ w Iw)|]. intros x w' (A1 & A2 & A3 & A4).
        split; [exact A1|]. split; [lia|]. split; [exact A3 | exact I].
      - intros; exact I. }
    eapply BPX_mono; [| | apply (BPX_bind false false _ _ (fun ok b2 => ok = true -> LJ b2) (fun _ _ => True))];
      [tauto | tauto | |].
    { apply (lift_fuel (back_dist_am (code_op here)) (fun w => is_mode (w_s w) = LEN /\ 0 <= is_length (w_s w) < 2 ^ 16)
               (fun _ ok w' => ok = true -> is_mode (w_s w') = LEN /\ 0 <= is_length (w_s w') < 2 ^ 31) false);
        [| intros w bs (Ma & Lb); cbv beta; rewrite w_s_refill; split; assumption | exact F1 | split; assumption].
      intros w Iw (Ma & Lb). eapply hpost_mono; [exact (dist_fuel _ w Iw Ma Lb)|]. intros x w' (A1 & A2 & A3 & A4).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3 | exact A4]. }
    intros ok b2 F2 P2. destruct ok; [| apply BPX_ret; [exact F2 | exact I]].
    unfold bseq at 1.
    eapply BPX_mono; [| | apply (BPX_bind false false _ _ (fun _ b3 => LJ b3) (fun _ _ => True))];
      [tauto | tauto | apply trip_fuel; [exact (P2 eq_refl) | exact F2] |].
    intros [] b3 F3 J3. eapply BPX_mono; [| | apply (bwhile_fuel 259 _ _ LJ b3 J3 F3)]; [tauto | tauto |].
    intros b4 J4 F4 _. apply trip_fuel; assumption.
  Qed.

  (* ---------------------------------------------------------------------- *)
  (** ** one step *)
  (* ---------------------------------------------------------------------- *)

  Lemma back_step_fuel_gen : forall b : bstT, FIb b -> BPXb true (fun _ _ => True) b (back_step inf outf b).
  Proof.
    intros b Fb. unfold back_step. rewrite bbind_bgets. cbv beta.
    destruct (Z.eqb_spec (is_mode (w_s (b_w b))) TYPE) as [E|N1]; [exact (TYPE_fuel b Fb E)|].
    destruct (Z.eqb_spec (is_mode (w_s (b_w b))) STORED) as [E|N2].
    { unfold bseq. eapply BPX_mono; [| | apply (BPX_bind true false _ _ (fun _ _ => True) (fun _ _ => True))];
        [reflexivity | tauto | apply STORED_fuel; assumption | intros x b' F' _; apply BPX_ret; [exact F' | exact I]]. }
    destruct (Z.eqb_spec (is_mode (w_s (b_w b))) TABLE) as [E|N3].
    { unfold bseq. eapply BPX_mono; [| | apply (BPX_bind true false _ _ (fun _ _ => True) (fun _ _ => True))];
        [reflexivity | tauto | apply TABLE_fuel; assumption | intros x b' F' _; apply BPX_ret; [exact F' | exact I]]. }
    destruct (Z.eqb_spec (is_mode (w_s (b_w b))) LEN) as [E|N4].
    { unfold bseq. eapply BPX_mono; [| | apply (BPX_bind true false _ _ (fun _ _ => True) (fun _ _ => True))];
        [reflexivity | tauto | apply LEN_fuel; assumption | intros x b' F' _; apply BPX_ret; [exact F' | exact I]]. }
    destruct (is_mode (w_s (b_w b)) =? DONE); [apply BPX_leave|].
    destruct (is_mode (w_s (b_w b)) =? BAD); apply BPX_leave.
  Qed.
End Arms.
