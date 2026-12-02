(** * spec/zmodel/InfBackFuelBM — inflateBack's loop never runs out of fuel: the callback layer (g-residue,
              ;        's BK_FUEL)

    [IW]: the record part of        's [bk_finv] (InfBackMu, with the two lines asked at        /       ); [muw]: the
    record part of [back_mu].  [HP strict w a]: a helper's answer keeps [IW], uses no input it was not given and
    lowers (strictly or not) [muw].  Over any in() callback with a pending-byte count [pend] that it serves from
    ([HIN]): [FI] / [MU] ([IW] / [muw] with the pending bytes), a refill keeps both ([refill_FI]) and a helper's [HP]
    facts carry over to the helper lifted through [lift_k] ([lift_k_fuel]).  InfBackFuelArms composes these into
    [back_step_fuel_gen]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvKit
  InflateInvTbl InfBack InfBackClinv InfBackArrs1 InfBackArrs5 InfBackFuelFast ModelRel.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(* ------------------------------------------------------------------------ *)
(** ** list facts for a refill *)
(* ------------------------------------------------------------------------ *)

Lemma arr_get_of_list_In_b : forall l i, 0 <= i < zlength l -> In (arr_get (arr_of_list l) i) l.
Proof.
  intros l i Hi. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 i 0).
  unfold arr_inb, arr_make. rewrite arr_len_init.
  replace ((0 <=? i) && (i <? 0 + zlength l) && ((0 <=? i) && (i <? zlength l))) with true
    by (symmetry; rewrite !andb_true_iff; rewrite !Z.leb_le, !Z.ltb_lt; lia).
  rewrite Z.sub_0_r. apply nth_In. unfold zlength in Hi. lia.
Qed.

Lemma Forall_arr_of_list_b : forall (P : Z -> Prop) l, Forall P l -> forall i, 0 <= i < zlength l ->
  P (arr_get (arr_of_list l) i).
Proof. intros P l H i Hi. apply (proj1 (Forall_forall P l) H). apply arr_get_of_list_In_b. exact Hi. Qed.

Lemma Forall_slice : forall (P : Z -> Prop) (a : arr) ofs n, 0 <= n ->
  (forall j, 0 <= j < n -> P (arr_get a (ofs + j))) -> Forall P (arr_slice a ofs n).
Proof.
  intros P a ofs n Hn H. apply Forall_forall. intros x Hx. unfold arr_slice in Hx.
  apply (In_nth _ _ 0) in Hx. destruct Hx as (k & Hk & <-). rewrite arr_slice_nat_length in Hk.
  rewrite arr_slice_nat_nth by exact Hk. apply H. lia.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** the record invariant and the measure *)
(* ------------------------------------------------------------------------ *)

Definition modet (m : Z) : Z := if (m =? DONE) || (m =? BAD) then 0 else 1.
Definition muw (w : iw) : Z := 2 * (8 * ir_have (w_r w) + ir_bits (w_r w)) + modet (is_mode (w_s w)).

Definition IW (w : iw) : Prop :=
  let s := w_s w in let r := w_r w in
  0 <= ir_have r < 2 ^ 31
  /\ 0 <= ir_bits r < 64 /\ 0 <= ir_hold r < 2 ^ ir_bits r
  /\ 0 <= ir_next r /\ (forall j, 0 <= j < ir_next r + ir_have r -> 0 <= arr_get (ic_input (w_c w)) j < 256)
  /\ (is_mode s = TYPE \/ is_mode s = STORED \/ is_mode s = TABLE \/ is_mode s = LEN \/ is_mode s = DONE
      \/ is_mode s = BAD)
  /\ (is_mode s = LEN -> tables_ok s = true)
  /\ arr_len (is_lens s) = 320 /\ arr_len (is_work s) = 288 /\ arr_len (is_codes s) = 1444
  /\ ARRB (is_lens s) (is_work s) (is_codes s)
  /\ is_sane s <> 0
  /\ 0 < is_wsize s < 2 ^ 32
  /\ 0 <= is_whave s <= is_wsize s /\ 0 <= is_wnext s <= is_wsize s
  /\ 0 <= ir_put r /\ 0 <= ir_left r /\ ir_put r + ir_left r = is_wsize s
  /\ (is_mode s <> BAD -> ir_bits r < 8)
  /\ (is_mode s = LEN -> tables_rep s).

Definition HP {A} (strict : bool) (w : iw) (a : ares A) : Prop :=
  match a with
  | ARun _ w' => IW w' /\ ir_have (w_r w') <= ir_have (w_r w) /\ (if strict then muw w' < muw w else muw w' <= muw w)
  | _ => True
  end.

(** a refill keeps the state *)
Lemma w_s_refill : forall w bs, w_s (refill w bs) = w_s w. Proof. reflexivity. Qed.

Section BM.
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

  Definition FI (b : bstT) : Prop := IW (b_w b) /\ ir_have (w_r (b_w b)) + pend (b_i b) < 2 ^ 31 /\ PI (b_i b).
  Definition MU (b : bstT) : Z :=
    2 * (8 * (ir_have (w_r (b_w b)) + pend (b_i b)) + ir_bits (w_r (b_w b))) + modet (is_mode (w_s (b_w b))).

  Definition BPX {A} (strict : bool) (P : A -> bstT -> Prop) (b : bstT) (r : @bres Ti To A) : Prop :=
    match r with
    | BOk _ x b' => FI b' /\ (if strict then MU b' < MU b else MU b' <= MU b) /\ P x b'
    | BOut _ _ => True
    end.

  Lemma MU_muw : forall b, MU b = muw (b_w b) + 16 * pend (b_i b).
  Proof. intros b. unfold MU, muw. lia. Qed.

  Lemma refill_FI : forall b, FI b -> snd (inf (b_i b)) <> [] ->
    FI (mkB (refill (b_w b) (snd (inf (b_i b)))) (fst (inf (b_i b))) (b_o b))
    /\ MU (mkB (refill (b_w b) (snd (inf (b_i b)))) (fst (inf (b_i b))) (b_o b)) = MU b.
  Proof.
    intros [[s c r] i o] (Hw & Hp & HPi) Hne. cbn [b_w b_i b_o] in *.
    destruct (HIN i HPi) as (Hp0 & HPi' & [E|(Ep & Fb)]); [contradiction|].
    set (bs := snd (inf i)) in *. set (i' := fst (inf i)) in *.
    pose proof (proj1 (HIN i' HPi')) as Hp0'.
    destruct Hw as (H1 & H2 & H3 & H4 & H5 & HR).
    cbn [w_s w_c w_r] in *.
    assert (Lr : zlength (rest_in (mkW s c r)) = ir_have r).
    { unfold rest_in. cbn [w_c w_r]. rewrite arr_slice_length. lia. }
    assert (Fr : Forall (fun v => 0 <= v < 256) (rest_in (mkW s c r))).
    { unfold rest_in. cbn [w_c w_r]. apply Forall_slice; [lia|]. intros j Hj. apply H5. lia. }
    pose proof (zlength_nonneg bs) as Lb.
    unfold refill. cbn [w_c w_r wset_r wset_c].
    split.
    - unfold FI, IW. cbn [b_w b_i w_s w_c w_r wset_r wset_c ic_input icset_input ir_have ir_next ir_bits ir_hold
                          ir_put ir_left irset_have irset_next].
      rewrite zlength_app, Lr.
      split; [|split; [lia | exact HPi']].
      split; [lia|]. split; [exact H2|]. split; [exact H3|]. split; [lia|].
      split; [intros j Hj; apply (Forall_arr_of_list_b (fun v => 0 <= v < 256)); [apply Forall_app; split; assumption |];
              rewrite zlength_app; lia|].
      exact HR.
    - unfold MU. cbn [b_w b_i w_s w_c w_r wset_r wset_c ir_have ir_bits irset_have irset_next].
      rewrite zlength_app, Lr. lia.
  Qed.

  (** an input helper, lifted: [HP] at every (re)start with the extra fact [R] about the start's state *)
  Lemma lift_k_fuel : forall {A} (a : AM A) (Q : iw -> Prop) (R : inflate_state -> A -> iw -> Prop) strict,
    (forall w, IW w -> Q w -> HP strict w (a w) /\ match a w with ARun x w' => R (w_s w) x w' | _ => True end) ->
    (forall w bs, Q w -> Q (refill w bs)) ->
    forall k b, FI b -> Q (b_w b) -> BPX strict (fun x b' => R (w_s (b_w b)) x (b_w b')) b (lift_k inf k a b).
  Proof.
    intros A a Q R strict H HQ. induction k as [|k IH]; intros b Fb Qb; cbn [lift_k];
      pose proof (H (b_w b) (proj1 Fb) Qb) as [HPa Ra];
      destruct (a (b_w b)) as [x w'|w'|rc w']; cbn [HP] in HPa; try exact I.
    1, 3: destruct HPa as (Iw & Hh & Hm); cbn [BPX]; destruct Fb as (Fw & Fp & Fi);
          split; [unfold FI; cbn [b_w b_i bset_w]; split; [exact Iw|]; split; [lia | exact Fi]|];
          split; [rewrite !MU_muw; cbn [b_w b_i bset_w]; destruct strict; lia | exact Ra].
    all: destruct (inf (b_i b)) as [i' bytes] eqn:EI; destruct bytes as [|y ys]; cbn [BPX]; try exact I.
    all: try (destruct k; exact I).
    pose proof (refill_FI b Fb) as RF. rewrite EI in RF. cbn [fst snd] in RF.
    destruct (RF ltac:(discriminate)) as [F' M'].
    pose proof (IH _ F' (HQ _ _ Qb)) as G. cbn [b_w] in G. rewrite w_s_refill in G.
    destruct (lift_k inf k a _) as [x2 b2|b2]; cbn [BPX] in G |- *; [|exact I].
    destruct G as (G1 & G2 & G3). split; [exact G1|]. split; [rewrite M' in G2; exact G2 | exact G3].
  Qed.
End BM.
