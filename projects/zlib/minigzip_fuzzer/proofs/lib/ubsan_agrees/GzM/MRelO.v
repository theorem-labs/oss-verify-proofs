(** * GzM.MRelO — GzM/MRel's lockstep tactics, the value relation's setter rules, and the related runs of
      Gz/GzOps (musl's wrappers, gz_error, gz_reset) (lps-gzio-model, 2026-10-21; E0's SIM_CALL_SOUND)

    Every rule takes each side's arguments separately, with an equation between them: the two sides compute the
    same integers from related states, but through different terms ([g_fd (set_seek 0 g2)] against
    [g_fd (set_seek 0 g1)]), and [req] proves those equations in a side goal, where unfolding the setters costs
    nothing. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel MRelU.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* Result relations                                                          *)
(* ------------------------------------------------------------------------- *)

(** A wrapper's result: the same on both sides, and a count is not negative. *)
Definition Rc (r1 r2 : Z + Z) : Prop := r1 = r2 /\ match r1 with inl k => 0 <= k | inr _ => True end.
Definition Rcr (n : Z) (r1 r2 : (Z * list Z) + Z) : Prop :=
  r1 = r2 /\ match r1 with inl (k, bs) => 0 <= k <= n /\ k = zlen bs | inr _ => True end.
(** write's: no more than the bytes given. *)
Definition Rcw (bs : list Z) (r1 r2 : Z + Z) : Prop :=
  Rc r1 r2 /\ match r1 with inl k => k <= zlen bs | inr _ => True end.
(** open's: the same fd, or both failed (the errnos may differ: [MRel.Ropen]). *)
Definition Rco (r1 r2 : Z + Z) : Prop :=
  match r1, r2 with inl k1, inl k2 => k1 = k2 /\ 0 <= k1 | inr _, inr _ => True | _, _ => False end.

Definition Ropt {A B} (R : A -> B -> Prop) (x : option A) (y : option B) : Prop :=
  match x, y with None, None => True | Some a, Some b => R a b | _, _ => False end.

(** An internal call's result: the states related, the C results equal; an API call's: the handles. *)
Definition Rgz {G1 G2 A} (R : G1 -> G2 -> Prop) (r1 : G1 * A) (r2 : G2 * A) : Prop :=
  R (fst r1) (fst r2) /\ snd r1 = snd r2.
Definition Ro {G1 G2 A} (R : G1 -> G2 -> Prop) (r1 : option G1 * A) (r2 : option G2 * A) : Prop :=
  Ropt R (fst r1) (fst r2) /\ snd r1 = snd r2.
Definition Rprod {A B C D} (R1 : A -> B -> Prop) (R2 : C -> D -> Prop) (x : A * C) (y : B * D) : Prop :=
  R1 (fst x) (fst y) /\ R2 (snd x) (snd y).

(** What the write side's loops leave alone: the mode, the size, [in] (its pointer and bytes), and whether
    next_in points into a caller's buffer (gz_write's large writes set avail_in again after each gz_comp). *)
Definition wkeep {ptr DS IS} (g h : gzst ptr DS IS) : Prop :=
  g_mode h = g_mode g /\ g_size h = g_size g /\ g_in h = g_in g /\ in_user h = in_user g /\ ssig h = ssig g
  (* zlib 1.4 (B1, 2026-11-12): ... and the pending skip (gz_zero reads it back after its gz_comp) *)
  /\ g_skip h = g_skip g.

Lemma in_end_strm : forall {ptr DS IS} (g h : gzst ptr DS IS), g_strm h = g_strm g -> in_end h = in_end g.
Proof. intros ptr DS IS g h E. unfold in_end. rewrite E. reflexivity. Qed.

Lemma in_user_strm : forall {ptr DS IS} (g h : gzst ptr DS IS), g_strm h = g_strm g -> in_user h = in_user g.
Proof. intros ptr DS IS g h E. unfold in_user. rewrite E. reflexivity. Qed.

Lemma ssig_strm : forall {ptr DS IS} (g h : gzst ptr DS IS), g_strm h = g_strm g -> ssig h = ssig g.
Proof. intros ptr DS IS g h E. unfold ssig, ubuf, soff. rewrite E. reflexivity. Qed.

(** What is left of the input after it moved forward [k] (from an offset that is not negative). *)
Lemma zlen_in_avail_adv : forall {ptr DS IS} (g : gzst ptr DS IS) k, 0 <= k -> 0 <= soff g ->
  zlen (in_avail (in_advance k g)) = Z.max 0 (zlen (in_avail g) - k).
Proof.
  intros ptr DS IS g k Hk Ho. unfold in_avail, in_advance, soff in *. cbn.
  destruct (s_src (g_strm g)) as [off|bs off]; cbn; unfold lsub, zlen;
    rewrite !length_firstn, !length_skipn; lia.
Qed.

(** The input moving forward keeps its end. *)
Lemma in_end_adv : forall {ptr DS IS} (g : gzst ptr DS IS) k, 0 <= k <= s_ain (g_strm g) ->
  (forall off, s_src (g_strm g) = SrcIn off -> 0 <= off) -> in_end (in_advance k g) = in_end g.
Proof.
  intros ptr DS IS g k Hk Ho. unfold in_end, in_advance. cbn.
  destruct (s_src (g_strm g)) as [off|bs off]; [| reflexivity]. specialize (Ho off eq_refl). lia.
Qed.

(** The stream kept, folded: [simpl] on the hypotheses would turn [g_strm] of a setter chain into a record, where
    the functions of the stream ([in_end], [in_user], [ssig]) no longer meet their rewrite rules. *)
Definition strm_eq {ptr DS IS} (g' g : gzst ptr DS IS) : Prop := g_strm g' = g_strm g.
Arguments strm_eq : simpl never.

(** What gz_error leaves alone. *)
Definition efr {ptr DS IS} (g g' : gzst ptr DS IS) : Prop :=
  g_in g' = g_in g /\ g_out g' = g_out g /\ strm_eq g' g /\ x_next (g_x g') = x_next (g_x g)
  /\ x_pos (g_x g') = x_pos (g_x g) /\ g_size g' = g_size g /\ g_mode g' = g_mode g
  /\ (x_have (g_x g') = x_have (g_x g) \/ x_have (g_x g') = 0)
  (* zlib 1.4 (B1, 2026-11-12): ... nor the pending skip *)
  /\ g_skip g' = g_skip g.

(* ------------------------------------------------------------------------- *)
(* Basic tactics (they find the effect bundle [RelHyps] in the context)      *)
(* ------------------------------------------------------------------------- *)

Ltac rh_of := match goal with H : RelHyps _ _ _ _ _ |- _ => constr:(H) end.
Ltac rret := let H := rh_of in apply (rh_ret _ _ _ _ _ H).
Ltac runr := let H := rh_of in apply (rh_unr _ _ _ _ _ H).
Ltac rbind R := let H := rh_of in apply (rh_bind _ _ _ _ _ H _ _ _ _ R); [| intros ? ? ?].
Ltac rmono R := let H := rh_of in apply (rh_mono _ _ _ _ _ H _ _ R); [| intros ? ? ?].

(** [gzu] in the hypotheses, only where it can apply (rewriting every hypothesis at every step was half a long
    walk's time). *)
Ltac rgzu_hyps :=
  repeat match goal with
  | H : context [in_avail (_ _ _)] |- _ => progress autorewrite with gzu in H
  | H : context [in_off (_ _ _)] |- _ => progress autorewrite with gzu in H
  | H : context [in_end (_ _ _)] |- _ => progress autorewrite with gzu in H
  end.

(** Hypotheses: split, destruct pairs, substitute variables. *)
Ltac rhyp :=
  try (progress cbv beta in * |-); try (progress simpl in * |-); rgzu_hyps;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : True |- _ => clear H
  | H : Rgz _ _ _ |- _ => unfold Rgz in H
  | H : Ro _ _ _ |- _ => unfold Ro in H
  | H : Rprod _ _ _ _ |- _ => unfold Rprod in H
  | H : efr _ _ |- _ => unfold efr in H
  | H : wkeep _ _ |- _ => unfold wkeep in H
  | H : Ropt _ ?x ?y |- _ => is_var x; is_var y; destruct x, y; cbn in H; try contradiction
  | H : MRel.RGo _ _ ?x ?y |- _ => is_var x; is_var y; destruct x, y; cbn in H; try contradiction
  | H : Rc _ _ |- _ => unfold Rc in H
  | H : Rco ?x ?y |- _ => is_var x; is_var y; destruct x, y; cbn [Rco] in H; try contradiction
  | H : Rcr _ _ _ |- _ => unfold Rcr in H
  | H : Rcw _ _ _ |- _ => unfold Rcw in H
  | H : Rsys _ _ |- _ => unfold Rsys in H
  | H : Rsysw _ _ _ |- _ => unfold Rsysw in H
  | H : Rsysr _ _ _ |- _ => unfold Rsysr in H
  | x : prod _ _ |- _ => destruct x
  | H : context [fst (_, _)] |- _ => cbn [fst snd] in H
  | H : context [snd (_, _)] |- _ => cbn [fst snd] in H
  | H : ?a = ?a |- _ => clear H
  | H : ?x = ?y |- _ => is_var y; subst y
  | H : Rsome ?x ?y |- _ => is_var x; is_var y; destruct x, y; cbn in H; try contradiction; clear H
  | H : Rsum _ _ ?x ?y |- _ => is_var x; is_var y; destruct x, y; cbn in H; try contradiction
  end.

(** Each test's outcome also as a proposition, for the implications the walker's facts carry (at the end
    tactic only: in [rhyp] it would rescan every test at every step). *)
Ltac rtests :=
  repeat match goal with
  | H : (?a =? ?b) = true |- _ =>
      lazymatch goal with _ : a = b |- _ => fail | _ => pose proof (proj1 (Z.eqb_eq a b) H) end
  | H : (?a =? ?b) = false |- _ =>
      lazymatch goal with _ : a <> b |- _ => fail | _ => pose proof (proj1 (Z.eqb_neq a b) H) end
  | H : negb (?a =? ?b) = true |- _ =>
      lazymatch goal with _ : a <> b |- _ => fail | _ => pose proof (proj1 (Z.eqb_neq a b) (proj1 (negb_true_iff _) H)) end
  | H : negb (?a =? ?b) = false |- _ =>
      lazymatch goal with _ : a = b |- _ => fail | _ => pose proof (proj1 (Z.eqb_eq a b) (proj1 (negb_false_iff _) H)) end
  end.

(** Reduce the gz state's setters and projections, and nothing else (a plain [cbn] unfolds [Z.mul]). *)
Ltac gsimp :=
  cbn [set_x set_mode set_fd set_size set_want set_in set_out set_direct set_junk set_how set_again set_start set_eof set_past
       set_level set_strategy set_reset set_skip set_skip14 set_seek set_err set_msg set_strm set_have set_xnext set_pos
       set_src set_ain set_nout set_aout set_z set_inb set_outb out_put in_advance
       g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_junk g_how g_again g_start g_eof g_past g_level
       g_strategy g_reset g_skip g_seek g_err g_msg g_strm x_have x_next x_pos s_src s_ain s_nout s_aout s_z
       b_ptr b_data fst snd is_some option_map].
Ltac gsimp_in H :=
  cbn [set_x set_mode set_fd set_size set_want set_in set_out set_direct set_junk set_how set_again set_start set_eof set_past
       set_level set_strategy set_reset set_skip set_skip14 set_seek set_err set_msg set_strm set_have set_xnext set_pos
       set_src set_ain set_nout set_aout set_z set_inb set_outb out_put in_advance
       g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_junk g_how g_again g_start g_eof g_past g_level
       g_strategy g_reset g_skip g_seek g_err g_msg g_strm x_have x_next x_pos s_src s_ain s_nout s_aout s_z
       b_ptr b_data fst snd is_some option_map] in H.

(** Rewrite the reference side's fields into the plain side's, through every [RG] in the context: in a hypothesis,
    and in the goal. *)
Ltac rsync_in E :=
  repeat match goal with
  | H : MRel.RG _ _ ?a ?b |- _ =>
      let C := constr:(rg_c _ _ _ _ H) in
      progress rewrite <- ?(rc_x _ _ C), <- ?(rc_mode _ _ C), <- ?(rc_fd _ _ C), <- ?(rc_path _ _ C),
        <- ?(rc_size _ _ C), <- ?(rc_want _ _ C), <- ?(rc_inp _ _ C), <- ?(rc_outp _ _ C), <- ?(rc_direct _ _ C), <- ?(rc_junk _ _ C), <- ?(rc_again _ _ C),
        <- ?(rc_how _ _ C), <- ?(rc_start _ _ C), <- ?(rc_eof _ _ C), <- ?(rc_past _ _ C), <- ?(rc_level _ _ C),
        <- ?(rc_strategy _ _ C), <- ?(rc_reset _ _ C), <- ?(rc_skip _ _ C), <- ?(rc_seek _ _ C),
        <- ?(rc_err _ _ C), <- ?(rc_src _ _ C), <- ?(rc_ain _ _ C), <- ?(rc_nout _ _ C), <- ?(rc_aout _ _ C),
        ?(in_avail_rg _ _ _ _ H), ?(in_off_rg _ _ _ _ H), ?(in_user_rg _ _ _ _ H), ?(ssig_rg _ _ _ _ H) in E
  end.
Ltac rsync :=
  repeat match goal with
  | H : MRel.RG _ _ ?a ?b |- _ =>
      let C := constr:(rg_c _ _ _ _ H) in
      progress rewrite <- ?(rc_x _ _ C), <- ?(rc_mode _ _ C), <- ?(rc_fd _ _ C), <- ?(rc_path _ _ C),
        <- ?(rc_size _ _ C), <- ?(rc_want _ _ C), <- ?(rc_inp _ _ C), <- ?(rc_outp _ _ C), <- ?(rc_direct _ _ C), <- ?(rc_junk _ _ C), <- ?(rc_again _ _ C),
        <- ?(rc_how _ _ C), <- ?(rc_start _ _ C), <- ?(rc_eof _ _ C), <- ?(rc_past _ _ C), <- ?(rc_level _ _ C),
        <- ?(rc_strategy _ _ C), <- ?(rc_reset _ _ C), <- ?(rc_skip _ _ C), <- ?(rc_seek _ _ C),
        <- ?(rc_err _ _ C), <- ?(rc_src _ _ C), <- ?(rc_ain _ _ C), <- ?(rc_nout _ _ C), <- ?(rc_aout _ _ C),
        ?(in_avail_rg _ _ _ _ H), ?(in_off_rg _ _ _ _ H), ?(in_user_rg _ _ _ _ H), ?(ssig_rg _ _ _ _ H)
  end.

(** An equation between the two sides' values (a side goal: the setters may be unfolded here). *)
(** The input's end after it moved forward, in the goal and the hypotheses (side conditions: the move is inside
    the input, and the plain state's offset is not negative, from any related state with that stream). *)
Ltac rwf_off :=
  let off := fresh "off" in let E := fresh "E" in
  intros off E; simpl in E; autorewrite with gzu in E;
  match goal with H : MRel.RG _ _ ?b _ |- _ => exact (wf_off _ (rg_wf _ _ _ _ H) off E) end.
Ltac radv_with ar :=
  repeat match goal with
  | |- context [in_end (in_advance ?k ?g)] => rewrite (in_end_adv g k); [| ar | rwf_off]
  | H : context [in_end (in_advance ?k ?g)] |- _ => rewrite (in_end_adv g k) in H; [| ar | rwf_off]
  end.
Ltac req := first [ reflexivity | gsimp; autorewrite with gzu gzv; try rsync; reflexivity
                  | gsimp; autorewrite with gzu gzv; try rsync; congruence ].
(** Length bounds of the byte lists the layer slices. *)
Lemma zlen_firstn_le : forall (l : list Z) n, zlen (firstn n l) <= Z.of_nat n.
Proof. intros l n. unfold zlen. rewrite length_firstn. lia. Qed.
Lemma zlen_lsub_le : forall l off n, zlen (lsub l off n) <= Z.max 0 n.
Proof. intros l off n. unfold lsub. pose proof (zlen_firstn_le (skipn (Z.to_nat off) l) (Z.to_nat n)). lia. Qed.
(** [simpl] leaves [zlen] of a literal list folded. *)
Lemma zlen_cons : forall {A} (x : A) l, zlen (x :: l) = 1 + zlen l.
Proof. intros A x l. unfold zlen. cbn [length]. lia. Qed.
Lemma zlen_nil : forall A, zlen (@nil A) = 0.
Proof. reflexivity. Qed.
Lemma zlen_one : forall {A} (x : A), zlen [x] = 1.
Proof. reflexivity. Qed.
Lemma zlen_app : forall {A} (l1 l2 : list A), zlen (l1 ++ l2) = zlen l1 + zlen l2.
Proof. intros A l1 l2. unfold zlen. rewrite length_app. lia. Qed.
Lemma zlen_nonneg : forall {A} (l : list A), 0 <= zlen l.
Proof. intros A l. unfold zlen. lia. Qed.
Lemma zlen_in_avail_le : forall {ptr DS IS} (g : gzst ptr DS IS), zlen (in_avail g) <= Z.max 0 (s_ain (g_strm g)).
Proof. intros ptr DS IS g. unfold in_avail. destruct (s_src (g_strm g)); apply zlen_lsub_le. Qed.
Lemma zlen_firstn_eq : forall (l : list Z) n, zlen (firstn n l) = Z.min (Z.of_nat n) (zlen l).
Proof. intros l n. unfold zlen. rewrite length_firstn. lia. Qed.
Lemma zlen_lsub_eq : forall l off n, zlen (lsub l off n) = Z.min (Z.max 0 n) (Z.max 0 (zlen l - Z.max 0 off)).
Proof. intros l off n. unfold lsub, zlen. rewrite length_firstn, length_skipn. lia. Qed.
Lemma zlen_skipn_eq : forall {A} (l : list A) n, zlen (skipn n l) = Z.max 0 (zlen l - Z.of_nat n).
Proof. intros A l n. unfold zlen. rewrite length_skipn. lia. Qed.
Ltac rbounds :=
  repeat match goal with
  | |- context [zlen (skipn ?n ?l)] =>
      lazymatch goal with _ : zlen (skipn n l) = _ |- _ => fail | _ => pose proof (zlen_skipn_eq l n) end
  | H : context [zlen (skipn ?n ?l)] |- _ =>
      lazymatch goal with _ : zlen (skipn n l) = _ |- _ => fail | _ => pose proof (zlen_skipn_eq l n) end
  | |- context [zlen (firstn ?n ?l)] =>
      lazymatch goal with _ : zlen (firstn n l) = _ |- _ => fail | _ => pose proof (zlen_firstn_eq l n) end
  | H : context [zlen (firstn ?n ?l)] |- _ =>
      lazymatch goal with _ : zlen (firstn n l) = _ |- _ => fail | _ => pose proof (zlen_firstn_eq l n) end
  | |- context [zlen (lsub ?l ?o ?n)] =>
      lazymatch goal with _ : zlen (lsub l o n) = _ |- _ => fail | _ => pose proof (zlen_lsub_eq l o n) end
  | H : context [zlen (lsub ?l ?o ?n)] |- _ =>
      lazymatch goal with _ : zlen (lsub l o n) = _ |- _ => fail | _ => pose proof (zlen_lsub_eq l o n) end
  | |- context [zlen (in_avail ?g)] =>
      lazymatch goal with _ : zlen (in_avail g) <= _ |- _ => fail | _ => pose proof (zlen_in_avail_le g) end
  | H : context [zlen (in_avail ?g)] |- _ =>
      lazymatch goal with _ : zlen (in_avail g) <= _ |- _ => fail | _ => pose proof (zlen_in_avail_le g) end
  | |- context [zlen (firstn ?n ?l)] =>
      lazymatch goal with _ : zlen (firstn n l) <= _ |- _ => fail | _ => pose proof (zlen_firstn_le l n) end
  | H : context [zlen (firstn ?n ?l)] |- _ =>
      lazymatch goal with _ : zlen (firstn n l) <= _ |- _ => fail | _ => pose proof (zlen_firstn_le l n) end
  | |- context [zlen (lsub ?l ?o ?n)] =>
      lazymatch goal with _ : zlen (lsub l o n) <= _ |- _ => fail | _ => pose proof (zlen_lsub_le l o n) end
  | H : context [zlen (lsub ?l ?o ?n)] |- _ =>
      lazymatch goal with _ : zlen (lsub l o n) <= _ |- _ => fail | _ => pose proof (zlen_lsub_le l o n) end
  | |- context [zlen ?l] =>
      lazymatch goal with _ : 0 <= zlen l |- _ => fail | _ => pose proof (zlen_nonneg l) end
  | H : context [zlen ?l] |- _ =>
      lazymatch goal with _ : 0 <= zlen l |- _ => fail | _ => pose proof (zlen_nonneg l) end
  end.
(** The well-formedness facts of every related plain state, for arithmetic. *)
Ltac rwf :=
  repeat match goal with
  | H : MRel.RG _ _ ?a _ |- _ =>
      lazymatch goal with
      | _ : 0 <= s_ain (g_strm a) < 2 ^ 31 |- _ => fail
      | _ => pose proof (wf_xnext _ (rg_wf _ _ _ _ H)); pose proof (wf_ain _ (rg_wf _ _ _ _ H));
             pose proof (wf_size _ (rg_wf _ _ _ _ H)); pose proof (wf_have _ (rg_wf _ _ _ _ H));
             pose proof (wf_want _ (rg_wf _ _ _ _ H)); pose proof (wf_nout _ (rg_wf _ _ _ _ H));
             pose proof (wf_skip _ (rg_wf _ _ _ _ H))
      end
  end.
(** [simpl] leaves [2 ^ n] as [Z.pow_pos 2 n], which lia reads as an unknown: back to its value. *)
Ltac rpow :=
  repeat match goal with
  | |- context [Z.pow_pos 2 ?b] =>
      let v := eval vm_compute in (Z.pow_pos 2 b) in lazymatch v with Z.pos _ => change (Z.pow_pos 2 b) with v end
  | H : context [Z.pow_pos 2 ?b] |- _ =>
      let v := eval vm_compute in (Z.pow_pos 2 b) in lazymatch v with Z.pos _ => change (Z.pow_pos 2 b) with v in H end
  end.
(** [simpl] turns [2 * x] into a match on [x], which lia cannot read: back to [2 * x]. *)
Ltac rmul2 :=
  repeat match goal with
  | H : context [match ?x with Z0 => Z0 | Zpos yy => Zpos (xO yy) | Zneg yy => Zneg (xO yy) end] |- _ =>
      change (match x with Z0 => Z0 | Zpos yy => Zpos (xO yy) | Zneg yy => Zneg (xO yy) end) with (2 * x) in H
  | |- context [match ?x with Z0 => Z0 | Zpos yy => Zpos (xO yy) | Zneg yy => Zneg (xO yy) end] =>
      change (match x with Z0 => Z0 | Zpos yy => Zpos (xO yy) | Zneg yy => Zneg (xO yy) end) with (2 * x)
  end.
(** Arithmetic side conditions, with the tests inside cased. *)
Ltac rarith :=
  rgzu_hyps; try (progress autorewrite with gzu); unfold UINT_MAX, INT_MAX, GZ_MAXPUT, GZ_READ, GZ_WRITE, GZ_NONE in *;
  rewrite ?zlen_app, ?zlen_one in *; rwf; rbounds; simpl in *; rmul2; gsimp; try rsync; rpow; rewrite ?zlen_app, ?zlen_one, ?zlen_cons, ?zlen_nil in *;
  unfold Z_NO_FLUSH, Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_FINISH, Z_BLOCK, Z_OK, Z_STREAM_END,
    Z_ERRNO, Z_STREAM_ERROR, Z_DATA_ERROR, Z_MEM_ERROR, Z_BUF_ERROR in *;
  repeat match goal with |- context [if ?b then _ else _] => destruct b eqn:? end;
  lia.
Ltac radv := radv_with ltac:(idtac; rarith).

(* ------------------------------------------------------------------------- *)
(* The value relation's setter rules                                         *)
(* ------------------------------------------------------------------------- *)

Section Setters.
Context {p1 p2 DS1 DS2 IS1 IS2 : Type}.
Variable RD : DS1 -> DS2 -> Prop.
Variable RI : IS1 -> IS2 -> Prop.
Local Notation G1 := (gzst p1 DS1 IS1).
Local Notation G2 := (gzst p2 DS2 IS2).
Local Notation RG := (RG RD RI).

(** A setter of fields no range and no well-formedness clause reads. *)
Local Ltac rg_ctl :=
  intros; subst;
  match goal with
  | H : RG _ _ |- _ =>
      let C := fresh "C" in let Hz := fresh "Hz" in let Hi := fresh "Hi" in let Ho := fresh "Ho" in
      let W := fresh "W" in
      destruct H as [C Hz Hi Ho W]; destruct C; destruct W
  end;
  split; gsimp; try assumption; try (constructor; gsimp; congruence); try (constructor; gsimp; assumption).

Lemma RG_err : forall (g1 : G1) (g2 : G2) e1 e2, RG g1 g2 -> e1 = e2 -> RG (set_err e1 g1) (set_err e2 g2).
Proof. rg_ctl. Qed.
Lemma RG_msg : forall (g1 : G1) (g2 : G2) m1 m2, RG g1 g2 -> option_map snd m1 = option_map snd m2 ->
  RG (set_msg m1 g1) (set_msg m2 g2).
Proof. rg_ctl. Qed.
Lemma RG_eof : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_eof v1 g1) (set_eof v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_past : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_past v1 g1) (set_past v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_how : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_how v1 g1) (set_how v2 g2).
Proof. rg_ctl. Qed.
(* zlib 1.4 (B1, 2026-11-12): the handle's two new fields *)
Lemma RG_junk : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_junk v1 g1) (set_junk v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_again : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_again v1 g1) (set_again v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_direct : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 ->
  RG (set_direct v1 g1) (set_direct v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_start : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_start v1 g1) (set_start v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_level : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_level v1 g1) (set_level v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_strategy : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 ->
  RG (set_strategy v1 g1) (set_strategy v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_reset : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_reset v1 g1) (set_reset v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_skip : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> 0 <= v1 ->
  RG (set_skip v1 g1) (set_skip v2 g2).
Proof. intros g1 g2 v v2 H E Hv. revert H E. rg_ctl. Qed.
Lemma RG_seek : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_seek v1 g1) (set_seek v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_want : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> 0 < v1 < 2 ^ 30 ->
  RG (set_want v1 g1) (set_want v2 g2).
Proof. intros g1 g2 v v2 H E Hv. revert H E. rg_ctl. Qed.
Lemma RG_fd : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_fd v1 g1) (set_fd v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_pos : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_pos v1 g1) (set_pos v2 g2).
Proof. rg_ctl. Qed.

(** x.have dropped to 0: the read range of [out] shrinks. *)
Lemma RG_have0 : forall (g1 : G1) (g2 : G2), RG g1 g2 -> RG (set_have 0 g1) (set_have 0 g2).
Proof.
  intros g1 g2 [C Hz Hi Ho W]. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - eapply agrees_mono; [exact Ho|]. intros i [Hr|(Hm & Hr)]; [left; exact Hr|]. gsimp_in Hr. lia.
  - destruct W; constructor; gsimp; try assumption; intros; lia.
Qed.

(** avail_in lowered: the read range of [in] shrinks. *)
Lemma RG_ain_le : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> 0 <= v1 <= s_ain (g_strm g1) ->
  RG (set_ain v1 g1) (set_ain v2 g2).
Proof.
  intros g1 g2 v v2 [C Hz Hi Ho W] <- Hv.
  assert (Ein : (in_end (set_ain v g1) <= in_end g1)%nat).
  { unfold in_end. gsimp. destruct (s_src (g_strm g1)); lia. }
  split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - eapply agrees_mono; [exact Hi|]. intros i Hr. unfold in_rng in *. lia.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption; try lia.
    + intros bs off E. specialize (wf_uoff bs off E). lia.
    + intros off E. specialize (wf_inroom off E). lia.
    + intros off E. specialize (wf_inroomw off E). lia.
Qed.

(** The mode changed while nothing is buffered for reading. *)
Lemma RG_mode : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> x_have (g_x g1) = 0 -> g_size g1 = 0 ->
  RG (set_mode v1 g1) (set_mode v2 g2).
Proof.
  intros g1 g2 v v2 [C Hz Hi Ho W] <- Eh Es. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - eapply agrees_mono; [exact Ho|]. intros i [Hr|(Hm & Hr)]; [left; exact Hr|]. gsimp_in Hr. lia.
  - destruct W; constructor; gsimp; try assumption.
    all: first [intros _; exact Eh | intros _ Hs0; lia | intros off E Hm0; pose proof (wf_inroomw off E); lia].
Qed.

(** Bytes taken from the read buffer: x.next moves up by [n], x.have down by [n]. *)
Lemma RG_xtake : forall (g1 : G1) (g2 : G2) X1 X2, RG g1 g2 -> X1 = X2 ->
  x_next X1 - x_next (g_x g1) = x_have (g_x g1) - x_have X1 ->
  0 <= x_next X1 - x_next (g_x g1) <= x_have (g_x g1) ->
  RG (set_x X1 g1) (set_x X2 g2).
Proof.
  intros g1 g2 X X2 [C Hz Hi Ho W] <- E1 E2. pose proof (wf_xnext _ W) as Hx. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - eapply agrees_mono; [exact Ho|]. intros i [Hr|(Hm & Hr)]; [left; exact Hr|]. gsimp_in Hm. gsimp_in Hr.
    right. split; [exact Hm | lia].
  - destruct W; constructor; gsimp; try assumption; lia.
Qed.

(** The shapes the gz layer takes bytes in. *)
Lemma RG_consume : forall (g1 : G1) (g2 : G2) a1 a2 b1 b2, RG g1 g2 -> a1 = a2 -> b1 = b2 ->
  a1 - x_next (g_x g1) = x_have (g_x g1) - b1 -> 0 <= a1 - x_next (g_x g1) <= x_have (g_x g1) ->
  RG (set_xnext a1 (set_have b1 g1)) (set_xnext a2 (set_have b2 g2)).
Proof.
  intros g1 g2 a1 a2 b1 b2 H <- <- E1 E2.
  change (RG (set_x (mkX b1 a1 (x_pos (g_x g1))) g1) (set_x (mkX b1 a1 (x_pos (g_x g2))) g2)).
  apply RG_xtake; [exact H | rewrite (rc_x _ _ (rg_c _ _ _ _ H)); reflexivity | cbn; lia | cbn; lia].
Qed.
Lemma RG_consume' : forall (g1 : G1) (g2 : G2) a1 a2 b1 b2, RG g1 g2 -> a1 = a2 -> b1 = b2 ->
  a1 - x_next (g_x g1) = x_have (g_x g1) - b1 -> 0 <= a1 - x_next (g_x g1) <= x_have (g_x g1) ->
  RG (set_have b1 (set_xnext a1 g1)) (set_have b2 (set_xnext a2 g2)).
Proof.
  intros g1 g2 a1 a2 b1 b2 H <- <- E1 E2.
  change (RG (set_x (mkX b1 a1 (x_pos (g_x g1))) g1) (set_x (mkX b1 a1 (x_pos (g_x g2))) g2)).
  apply RG_xtake; [exact H | rewrite (rc_x _ _ (rg_c _ _ _ _ H)); reflexivity | cbn; lia | cbn; lia].
Qed.
Lemma RG_consume_pos : forall (g1 : G1) (g2 : G2) a1 a2 c1 c2 b1 b2, RG g1 g2 -> a1 = a2 -> b1 = b2 -> c1 = c2 ->
  a1 - x_next (g_x g1) = x_have (g_x g1) - b1 -> 0 <= a1 - x_next (g_x g1) <= x_have (g_x g1) ->
  RG (set_xnext a1 (set_pos c1 (set_have b1 g1))) (set_xnext a2 (set_pos c2 (set_have b2 g2))).
Proof.
  intros g1 g2 a1 a2 c1 c2 b1 b2 H <- <- <- E1 E2.
  change (RG (set_x (mkX b1 a1 c1) g1) (set_x (mkX b1 a1 c1) g2)).
  apply RG_xtake; [exact H | reflexivity | cbn; lia | cbn; lia].
Qed.

(** gz_open's fresh state. *)
Lemma RG_g0 : forall (p : p1) (p' : p2) (q : p1) (q' : p2) mode fd path direct level strategy,
  RG (mkGz p (mkX 0 0 0) mode fd (q, path) 0 GZBUFSIZE (mkBuf None []) (mkBuf None []) direct 0 LOOK 0 0 0 0 level
        strategy 0 0 0 Z_OK None (mkStrm (SrcIn 0) 0 0 0 ZNone))
     (mkGz p' (mkX 0 0 0) mode fd (q', path) 0 GZBUFSIZE (mkBuf None []) (mkBuf None []) direct 0 LOOK 0 0 0 0 level
        strategy 0 0 0 Z_OK None (mkStrm (SrcIn 0) 0 0 0 ZNone)).
Proof.
  intros. split.
  - constructor; reflexivity.
  - exact I.
  - split; [reflexivity | intros; reflexivity].
  - split; [reflexivity | intros; reflexivity].
  - constructor; cbn; intros; try lia; try discriminate; try (split; reflexivity);
      match goal with E : SrcIn _ = SrcIn _ |- _ => inversion E; lia end.
Qed.

End Setters.

(** The setter rules, for [rg] (dispatched on the plain side's outer setter). *)
Ltac rg_step :=
  match goal with
  | |- MRel.RG _ _ (if ?b then _ else _) (if ?b then _ else _) => destruct b
  | |- MRel.RG _ _ (set_err _ _) _ => eapply RG_err
  | |- MRel.RG _ _ (set_msg _ _) _ => eapply RG_msg
  | |- MRel.RG _ _ (set_eof _ _) _ => eapply RG_eof
  | |- MRel.RG _ _ (set_past _ _) _ => eapply RG_past
  | |- MRel.RG _ _ (set_how _ _) _ => eapply RG_how
  | |- MRel.RG _ _ (set_junk _ _) _ => eapply RG_junk
  | |- MRel.RG _ _ (set_again _ _) _ => eapply RG_again
  | |- MRel.RG _ _ (set_skip14 _ _) _ => unfold set_skip14
  | |- MRel.RG _ _ (set_direct _ _) _ => eapply RG_direct
  | |- MRel.RG _ _ (set_start _ _) _ => eapply RG_start
  | |- MRel.RG _ _ (set_level _ _) _ => eapply RG_level
  | |- MRel.RG _ _ (set_strategy _ _) _ => eapply RG_strategy
  | |- MRel.RG _ _ (set_reset _ _) _ => eapply RG_reset
  | |- MRel.RG _ _ (set_skip _ _) _ => eapply RG_skip
  | |- MRel.RG _ _ (set_seek _ _) _ => eapply RG_seek
  | |- MRel.RG _ _ (set_want _ _) _ => eapply RG_want
  | |- MRel.RG _ _ (set_fd _ _) _ => eapply RG_fd
  | |- MRel.RG _ _ (set_pos _ _) _ => eapply RG_pos
  | |- MRel.RG _ _ (set_have 0 _) _ => eapply RG_have0
  | |- MRel.RG _ _ (set_mode _ _) _ => eapply RG_mode
  | |- MRel.RG _ _ (set_ain _ _) _ => eapply RG_ain_le
  | |- MRel.RG _ _ (set_xnext _ (set_have _ _)) _ => eapply RG_consume
  | |- MRel.RG _ _ (set_have _ (set_xnext _ _)) _ => eapply RG_consume'
  | |- MRel.RG _ _ (set_xnext _ (set_pos _ (set_have _ _))) _ => eapply RG_consume_pos
  | |- MRel.RG _ _ (mkGz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ => eapply RG_g0
  end.
(** [RG] of two setter chains over related states; [ext] adds rules. *)
(** A zlib state reset on both sides stays related. *)
Ltac rzlib :=
  let H := rh_of in
  first [ apply (rh_d_reset _ _ _ _ _ H); assumption | apply (rh_i_reset _ _ _ _ _ H); assumption ].
Ltac rg_with ext :=
  try rsync; repeat (first [ext | rg_step]); first [eassumption | req | rarith | rzlib].
Ltac rg := rg_with fail.

(** Modus ponens on the hypotheses, for the facts the walker leaves as implications. *)
Ltac rmp := repeat match goal with H : ?P -> ?Q, H' : ?P |- _ => specialize (H H') end.

(** More leaf rules, for the files that need them ([Ltac rleaf_ext ::= ...]). *)
Ltac rleaf_ext := fail.

(** A leaf about a state gz_error returned: its stream is the one before ([strm_eq]). *)
Ltac rstrm := repeat match goal with H : strm_eq ?a ?x |- context [g_strm ?a] => unfold strm_eq in H; rewrite H; clear H end;
  gsimp.
(** A leaf an implication in the context concludes: its premises by assumption or arithmetic. *)
Ltac rback := simpl;
  match goal with
  | H : _ -> _ -> _ -> ?G |- ?G => apply H; first [assumption | req | rarith]
  | H : _ -> _ -> ?G |- ?G => apply H; first [assumption | req | rarith]
  | H : _ -> ?G |- ?G => apply H; first [assumption | req | rarith]
  end.
(** Specialize every implication in the context whose premise [prover] shows. *)
Ltac rspec_with prover :=
  repeat match goal with
  | H : ?P -> ?Q |- _ =>
      lazymatch type of P with
      | Prop => let Hp := fresh "Hp" in assert (Hp : P) by prover; specialize (H Hp); clear Hp
      end
  end.
(** A premise: a hypothesis, arithmetic on the codes, or [in_user] of related states. *)
Ltac rprem := first [ assumption | reflexivity
                    | unfold Z_OK, Z_NO_FLUSH, Z_FINISH, Z_BLOCK, Z_STREAM_ERROR, Z_ERRNO, Z_MEM_ERROR, Z_BUF_ERROR,
                        Z_DATA_ERROR in *; lia
                    | lazymatch goal with |- context [in_user _] => intros; autorewrite with gzv in *; congruence end ].
Ltac rspec := rspec_with rprem.
(** ... or arithmetic, except where [rprem] already decides: a result code at -1, a flag, [in_user], and
    [0 < in_off _] (the premise of the write side's implications on next_in's offset, which the arithmetic itself
    reads: [lia] takes implications).  [rspec_with] retries every premise it has not shown after each one it
    shows, so a failing [rarith] there costs once per round. *)
Ltac rprem2 := first [ rprem
                     | lazymatch goal with
                       | |- 0 < in_off _ => fail
                       | |- _ = -1 => fail
                       | |- _ = true => fail
                       | |- _ = false => fail
                       | |- in_user _ = true -> _ => fail
                       | _ => rarith
                       end ].
Ltac rleaf2 := first [ rstrm; first [req | rarith] | rback
                     | rspec_with ltac:(first [rprem | rarith]); rhyp; rmp; first [assumption | req | rarith | rback] ].

(** What the walker leaves: a relation between two results. *)
Ltac rfin_with rgt :=
  cbn [fst snd]; first [ exact I | assumption | reflexivity
        | match goal with
          | |- Ro _ _ _ => unfold Ro; cbn [fst snd]; rfin_with rgt
          | |- Rgz _ _ _ => unfold Rgz; cbn [fst snd]; rfin_with rgt
          | |- Rprod _ _ _ _ => unfold Rprod; cbn [fst snd]; rfin_with rgt
          | |- Ropt _ _ _ => unfold Ropt; cbn [fst snd]; rfin_with rgt
          | |- MRel.RGo _ _ _ _ => unfold MRel.RGo; cbn [fst snd]; rfin_with rgt
          | |- _ /\ _ => split; rfin_with rgt
          | |- _ \/ _ =>
              first [ right; assumption | left; assumption | left; rfin_with rgt | right; rfin_with rgt
                    | match goal with H : _ \/ _ |- _ => destruct H as [H|H]; rfin_with rgt end
                    (* a result code the walker left open: its two cases *)
                    | match goal with H : ?r = -1 -> _ |- _ =>
                        lazymatch goal with
                        | _ : r = -1 |- _ => fail | _ : r <> -1 |- _ => fail
                        | _ => destruct (Z.eq_dec r (-1)); rmp; rfin_with rgt
                        end
                      end ]
          | |- _ -> _ => let Hi := fresh "Hi" in intro Hi; try (progress autorewrite with gzv in Hi); rmp; rfin_with rgt
          | |- MRel.RG _ _ _ _ => rgt
          | |- wkeep _ _ => unfold wkeep; rfin_with rgt
          | |- in_end _ = in_end _ =>
              first [ req | apply in_end_strm; req
                    | repeat match goal with H : strm_eq _ _ |- _ => unfold strm_eq in H end;
                      repeat match goal with H : g_strm ?a = g_strm ?x |- _ =>
                               apply in_end_strm in H; autorewrite with gzu in H end;
                      radv; autorewrite with gzu in *; req ]
          | |- in_user _ = in_user _ =>
              first [ req
                    | repeat match goal with H : strm_eq _ _ |- _ => unfold strm_eq in H end;
                      repeat match goal with H : g_strm ?a = g_strm ?x |- _ =>
                               apply in_user_strm in H; autorewrite with gzu gzv in H end;
                      autorewrite with gzu gzv in *; req ]
          | |- ssig _ = ssig _ =>
              first [ req
                    | repeat match goal with H : strm_eq _ _ |- _ => unfold strm_eq in H end;
                      repeat match goal with H : g_strm ?a = g_strm ?x |- _ =>
                               apply ssig_strm in H; autorewrite with gzu gzv in H end;
                      autorewrite with gzu gzv in *; req ]
          | |- _ => first [req | rarith | radv; req | exfalso; rarith | rleaf2 | rleaf_ext]
          end ].
Ltac rfin := rtests; rmp; rfin_with ltac:(idtac; rg).

(* ------------------------------------------------------------------------- *)
(* The effects with each side's arguments, and Gz/GzOps                      *)
(* ------------------------------------------------------------------------- *)


Section Ops.
Context {M1 M2 : Type -> Type} {p1 p2 DS1 DS2 IS1 IS2 : Type}.
Context {ops1 : gz_ops M1 p1 DS1 IS1} {ops2 : gz_ops M2 p2 DS2 IS2}.
Context {RD : DS1 -> DS2 -> Prop} {RI : IS1 -> IS2 -> Prop}.
Context {RM : forall A B, (A -> B -> Prop) -> M1 A -> M2 B -> Prop}.
Arguments RM {A B}.
Variable RH : RelHyps ops1 ops2 RD RI (@RM).
Local Notation G1 := (gzst p1 DS1 IS1).
Local Notation G2 := (gzst p2 DS2 IS2).
Local Notation RG := (RG RD RI).

Lemma W_malloc : forall n1 n2, n1 = n2 -> RM Rsome (gmalloc ops1 n1) (gmalloc ops2 n2).
Proof. intros n1 n2 <-. apply (rh_malloc _ _ _ _ _ RH). Qed.
Lemma W_fresh : forall q1 q2 n1 n2, n1 = n2 ->
  RM (fun l1 l2 => length l1 = length l2 /\ length l1 = Z.to_nat n1) (gfresh ops1 q1 n1) (gfresh ops2 q2 n2).
Proof. intros q1 q2 n1 n2 <-. apply (rh_fresh _ _ _ _ _ RH). Qed.
Lemma W_write : forall fd1 fd2 bs1 bs2, fd1 = fd2 -> bs1 = bs2 ->
  RM (Rsysw bs1) (gsys_write ops1 fd1 bs1) (gsys_write ops2 fd2 bs2).
Proof. intros fd1 fd2 bs1 bs2 <- <-. apply (rh_write _ _ _ _ _ RH). Qed.
Lemma W_lseek : forall fd1 fd2 o1 o2 w1 w2, fd1 = fd2 -> o1 = o2 -> w1 = w2 ->
  RM Rsys (gsys_lseek ops1 fd1 o1 w1) (gsys_lseek ops2 fd2 o2 w2).
Proof. intros fd1 fd2 o1 o2 w1 w2 <- <- <-. apply (rh_lseek _ _ _ _ _ RH). Qed.
Lemma W_close : forall fd1 fd2, fd1 = fd2 -> RM Rsys (gsys_close ops1 fd1) (gsys_close ops2 fd2).
Proof. intros fd1 fd2 <-. apply (rh_close _ _ _ _ _ RH). Qed.
Lemma W_d_init2 : forall l1 l2 s1 s2, l1 = l2 -> s1 = s2 -> RM (Rsum RD eq) (gd_init2 ops1 l1 s1) (gd_init2 ops2 l2 s2).
Proof. intros l1 l2 s1 s2 <- <-. apply (rh_d_init2 _ _ _ _ _ RH). Qed.

Lemma sys_failed_ok : forall r, -4095 <= r -> sys_failed r = false -> 0 <= r.
Proof. intros r H E. unfold sys_failed in E. apply andb_false_iff in E. destruct E as [E|E]; lia. Qed.

Local Ltac rsys_tail :=
  rret; split; [reflexivity|];
  match goal with
  | |- match (if ?b then _ else _) with _ => _ end => destruct b eqn:?; [exact I | apply sys_failed_ok; assumption]
  end.

Lemma R_c_write : forall fd1 fd2 bs1 bs2, fd1 = fd2 -> bs1 = bs2 ->
  RM (Rcw bs1) (c_write ops1 fd1 bs1) (c_write ops2 fd2 bs2).
Proof.
  intros fd fd2 bs bs2 <- <-. unfold c_write. rbind (Rsysw bs); [apply (rh_write _ _ _ _ _ RH)|].
  destruct H as [[E V] B]. subst. rret. split; [split; [reflexivity|] |].
  - destruct (sys_failed b) eqn:Ef; [exact I | apply sys_failed_ok; assumption].
  - destruct (sys_failed b); [exact I | exact B].
Qed.

Lemma R_c_lseek : forall fd1 fd2 o1 o2 w1 w2, fd1 = fd2 -> o1 = o2 -> w1 = w2 ->
  RM Rc (c_lseek ops1 fd1 o1 w1) (c_lseek ops2 fd2 o2 w2).
Proof.
  intros fd fd2 off o2 w w2 <- <- <-. unfold c_lseek. rbind Rsys; [apply (rh_lseek _ _ _ _ _ RH)|].
  destruct H as [E V]. subst. rsys_tail.
Qed.

Lemma R_c_close : forall fd1 fd2, fd1 = fd2 -> RM Rc (c_close ops1 fd1) (c_close ops2 fd2).
Proof.
  intros fd fd2 <-. unfold c_close. rbind Rsys; [apply (rh_close _ _ _ _ _ RH)|]. destruct H as [E V]. subst.
  rret. split; [reflexivity|].
  destruct (b =? - EINTR) eqn:Ei; cbn; [reflexivity|].
  destruct (sys_failed b) eqn:Ef; [exact I | apply sys_failed_ok; assumption].
Qed.

Lemma R_c_read : forall fd1 fd2 n1 n2, fd1 = fd2 -> n1 = n2 -> RM (Rcr n1) (c_read ops1 fd1 n1) (c_read ops2 fd2 n2).
Proof.
  intros fd fd2 n n2 <- <-. unfold c_read. rbind (Rsysr n); [apply (rh_read _ _ _ _ _ RH)|].
  (* minigzip (S1, 2026-11-12): [Rsysr] lets a read answer an errno again (not EAGAIN): the 1.3.1 proof *)
  destruct a as [r bs]. destruct H as (E & V & _ & B). subst. cbn [fst snd] in *.
  rret. split; [reflexivity|]. destruct (sys_failed r) eqn:Ef; [exact I|].
  pose proof (sys_failed_ok r V Ef) as P. destruct (B P). lia.
Qed.

Lemma R_c_open : forall p1' p2' fl1 fl2 md1 md2, p1' = p2' -> fl1 = fl2 -> md1 = md2 -> open_pathb p1' = true ->
  RM Rco (c_open ops1 p1' fl1 md1) (c_open ops2 p2' fl2 md2).
Proof.
  intros path p2' fl fl2 md md2 <- <- <- Hp. unfold c_open.
  apply (rh_bind _ _ _ _ _ RH _ _ _ _ Ropen); [apply (rh_open _ _ _ _ _ RH); exact Hp|].
  intros r1 r2 (E & S & V1 & V2).
  destruct (Z_lt_le_dec r1 0) as [P|P].
  - assert (P2 : r2 < 0) by (apply S; exact P).
    replace (0 <=? r1) with false by (symmetry; apply Z.leb_gt; exact P).
    replace (0 <=? r2) with false by (symmetry; apply Z.leb_gt; exact P2).
    cbn [andb]. rbind (fun (_ : unit) (_ : unit) => True); [rret; exact I|].
    rret.
    replace (sys_failed r1) with true
      by (symmetry; unfold sys_failed; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    replace (sys_failed r2) with true
      by (symmetry; unfold sys_failed; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    exact I.
  - specialize (E P). subst r2.
    rbind (fun (_ : unit) (_ : unit) => True).
    + destruct ((0 <=? r1) && negb (Z.land fl O_CLOEXEC =? 0)).
      * rbind Rsys; [apply (rh_fcntl _ _ _ _ _ RH)|]. rret. exact I.
      * rret. exact I.
    + rret.
      replace (sys_failed r1) with false
        by (symmetry; unfold sys_failed; apply andb_false_iff; right; apply Z.ltb_ge; exact P).
      cbn [Rco]. split; [reflexivity | exact P].
Qed.

Lemma R_gz_error : forall (g1 : G1) (g2 : G2) err msg, RG g1 g2 ->
  RM (fun g1' g2' => RG g1' g2' /\ efr g1 g1' /\ efr g2 g2' /\ (err <> Z_OK -> g_err g1' <> Z_OK))
     (gz_error ops1 g1 err msg) (gz_error ops2 g2 err msg).
Proof.
  intros g1 g2 err msg H. unfold gz_error.
  rbind (fun h1 h2 => RG h1 h2 /\ efr g1 h1 /\ efr g2 h2 /\ g_err h1 = g_err g1).
  - pose proof (rc_msg _ _ (rg_c _ _ _ _ H)) as Em.
    destruct (g_msg g1) as [[q1 m1]|] eqn:E1, (g_msg g2) as [[q2 m2]|] eqn:E2; cbn in Em; try discriminate.
    + rbind (fun (_ : unit) (_ : unit) => True).
      * rewrite <- (rc_err _ _ (rg_c _ _ _ _ H)). destruct (negb (g_err g1 =? Z_MEM_ERROR)).
        -- apply (rh_free _ _ _ _ _ RH).
        -- rret. exact I.
      * rret. split; [apply RG_msg; [exact H | reflexivity]|]. unfold efr, strm_eq. gsimp. intuition.
    + rret. split; [exact H|]. unfold efr, strm_eq. intuition.
  - destruct H0 as (H1 & F1 & F2 & _). cbv zeta.
    (* zlib 1.4 (B1, 2026-11-12): gz_error sets the error on the state as it is (x.have is kept) *)
    rename a into h1. rename b into h2.
    assert (F3 : forall e (z : option (p1 * list Z)) (z' : option (p2 * list Z)),
               efr g1 (set_msg z (set_err e h1)) /\ efr g2 (set_msg z' (set_err e h2))).
    { intros. unfold efr, strm_eq in *. gsimp. intuition. }
    assert (F4 : forall (x : G1), (g_err x = err \/ g_err x = Z_MEM_ERROR) -> err <> Z_OK -> g_err x <> Z_OK).
    { intros x [->| ->] Hn; [exact Hn | unfold Z_MEM_ERROR, Z_OK; lia]. }
    destruct msg as [m|].
    + destruct (err =? Z_MEM_ERROR).
      * rret. split; [rg|]. refine (conj (proj1 (F3 _ _ None)) (conj (proj2 (F3 _ None _)) _)).
        apply F4. left. reflexivity.
      * gsimp. rewrite <- (rc_path _ _ (rg_c _ _ _ _ H1)).
        rbind (@Rsome p1 p2); [apply (rh_malloc _ _ _ _ _ RH)|]. rhyp.
        -- rret. split; [apply RG_msg; [rg | reflexivity]|].
           refine (conj (proj1 (F3 _ _ None)) (conj (proj2 (F3 _ None _)) _)). apply F4. left. reflexivity.
        -- rret. split; [rg|]. refine (conj (proj1 (F3 _ _ None)) (conj (proj2 (F3 _ None _)) _)).
           apply F4. right. reflexivity.
    + rret. split; [rg|]. refine (conj (proj1 (F3 _ _ None)) (conj (proj2 (F3 _ None _)) _)).
      apply F4. left. reflexivity.
Qed.

Lemma R_gz_error_f : forall (g1 : G1) (g2 : G2) err1 err2 msg1 msg2, RG g1 g2 -> err1 = err2 -> msg1 = msg2 ->
  RM (fun g1' g2' => RG g1' g2' /\ efr g1 g1' /\ efr g2 g2') (gz_error ops1 g1 err1 msg1) (gz_error ops2 g2 err2 msg2).
Proof.
  intros g1 g2 err e2 msg m2 H <- <-. eapply (rh_mono _ _ _ _ _ RH); [apply R_gz_error; exact H|].
  intros a b (Hab & F1 & F2 & _). split; [exact Hab | split; assumption].
Qed.

(** An error that is not Z_OK leaves the handle in error (gz_comp's -1 returns, for gz_write's callers). *)
Lemma R_gz_error_ne : forall (g1 : G1) (g2 : G2) err1 err2 msg1 msg2, RG g1 g2 -> err1 = err2 -> msg1 = msg2 ->
  err1 <> Z_OK ->
  RM (fun g1' g2' => RG g1' g2' /\ efr g1 g1' /\ efr g2 g2' /\ g_err g1' <> Z_OK)
     (gz_error ops1 g1 err1 msg1) (gz_error ops2 g2 err2 msg2).
Proof.
  intros g1 g2 err e2 msg m2 H <- <- Hn. eapply (rh_mono _ _ _ _ _ RH); [apply R_gz_error; exact H|].
  intros a b (Hab & F1 & F2 & F3). split; [exact Hab | split; [exact F1 | split; [exact F2 | exact (F3 Hn)]]].
Qed.

Lemma R_gz_error_rg : forall (g1 : G1) (g2 : G2) err1 err2 msg1 msg2, RG g1 g2 -> err1 = err2 -> msg1 = msg2 ->
  RM RG (gz_error ops1 g1 err1 msg1) (gz_error ops2 g2 err2 msg2).
Proof.
  intros g1 g2 err e2 msg m2 H <- <-. eapply (rh_mono _ _ _ _ _ RH); [apply R_gz_error; exact H|].
  intros a b [Hab _]. exact Hab.
Qed.

Lemma R_gz_reset : forall (g1 : G1) (g2 : G2), RG g1 g2 -> RM RG (gz_reset ops1 g1) (gz_reset ops2 g2).
Proof.
  intros g1 g2 H. unfold gz_reset. cbv zeta. gsimp. rewrite <- (rc_mode _ _ (rg_c _ _ _ _ H)).
  rbind (fun (h1 : G1) (h2 : G2) => RG h1 h2).
  - apply R_gz_error_rg; [| reflexivity | reflexivity]. destruct (g_mode g1 =? GZ_READ); rg.
  - rret. apply RG_ain_le; [rg | reflexivity |]. gsimp. pose proof (wf_ain _ (rg_wf _ _ _ _ H0)). lia.
Qed.

End Ops.

(* ------------------------------------------------------------------------- *)
(* The walker                                                                *)
(* ------------------------------------------------------------------------- *)

(** A side goal of a call rule. *)
Ltac rside := first [ rg | req | rarith | assumption ].
(** An error code that is not Z_OK. *)
Ltac rerr_ne := unfold Z_OK, Z_ERRNO, Z_STREAM_ERROR, Z_DATA_ERROR, Z_MEM_ERROR, Z_BUF_ERROR; lia.

(** The effects and GzOps' runs, for [rwalk]'s binds (the relation comes from the rule). *)
Ltac rc_O :=
  let H := rh_of in
  first [ apply (rh_free _ _ _ _ _ H) | apply (rh_i_init2 _ _ _ _ _ H)
        | eapply (W_malloc H); rside | eapply (W_fresh H); rside | eapply (W_write H); rside
        | eapply (W_lseek H); rside | eapply (W_close H); rside | eapply (W_d_init2 H); rside
        | apply (rh_d_end _ _ _ _ _ H); assumption | apply (rh_i_end _ _ _ _ _ H); assumption
        | eapply (R_c_write H); rside | eapply (R_c_read H); rside | eapply (R_c_lseek H); rside
        | eapply (R_c_close H); rside | eapply (R_c_open H); rside
        | match goal with |- _ (gz_error _ _ ?e _) _ =>
            let Hn := fresh "Hn" in assert (Hn : e <> Z_OK) by rerr_ne;
            eapply (R_gz_error_ne H); [rside | rside | rside | exact Hn]
          end
        | eapply (R_gz_error_f H); rside | eapply (R_gz_reset H); rside ].

(** The default relation at two result types: [RG] on states, [RGo] on handles, pairwise on pairs, [True] on
    [unit], equality elsewhere. *)
Ltac rrel RD RI T1 T2 :=
  match T1 with
  | gzst ?a ?b ?c => match T2 with gzst ?a' ?b' ?c' => constr:(@MRel.RG a a' b b' c c' RD RI) end
  | option (gzst ?a ?b ?c) =>
      match T2 with option (gzst ?a' ?b' ?c') => constr:(@MRel.RGo a a' b b' c c' RD RI) end
  | prod ?A ?B =>
      match T2 with
      | prod ?A' ?B' => let R1 := rrel RD RI A A' in let R2 := rrel RD RI B B' in constr:(Rprod R1 R2)
      end
  | unit => constr:(fun (_ : unit) (_ : unit) => True)
  | ?X => match T2 with X => constr:(@eq X) end
  end.

(** The default relation of a bind head the walker walks itself, by its result type. *)
Ltac rdef m1 m2 :=
  let H := rh_of in
  match type of H with
  | RelHyps _ _ ?RD ?RI _ =>
      match type of m1 with
      | _ ?T1 => match type of m2 with _ ?T2 => rrel RD RI T1 T2 end
      end
  end.

(** Two tests that disagree on related states: a contradiction ([nrm] unfolds the caller's predicates). *)
Ltac rkill_body nrm E1 E2 :=
  exfalso; gsimp_in E1; gsimp_in E2; try nrm E1; try nrm E2; gsimp_in E1; gsimp_in E2;
  rsync_in E1; rsync_in E2; first [congruence | rewrite E1 in E2; discriminate
                                  | simpl in E1, E2; rsync_in E1; rsync_in E2; first [congruence | rewrite E1 in E2; discriminate]].
(** ... against the test just cased, [E] (each new test meets every older one once, not every pair again). *)
Ltac rkill1 nrm E :=
  lazymatch type of E with
  | _ = true => match goal with E2 : _ = false |- _ => rkill_body nrm E E2 end
  | _ = false => match goal with E2 : _ = true |- _ => rkill_body nrm E2 E end
  end.
(** Case [b], then try to kill the branch against the older tests. *)
Ltac rcase nrm b := let E := fresh "Hb" in destruct b eqn:E; try (rkill1 nrm E).
Ltac rcase2 nrm b1 b2 :=
  let E1 := fresh "Hb" in let E2 := fresh "Hb" in
  destruct b1 eqn:E1; destruct b2 eqn:E2; try (rkill1 nrm E2); try (rkill1 nrm E1).

(** A test in a bind head's arguments, cased before the head is walked at its default relation, so that [rc] sees
    each branch's arguments.  Off by default (it doubles what follows the head); a file that needs it turns it on with
    [Ltac rbind_case ::= rbind_case_on]. *)
Ltac rbind_case m1 m2 nrm := fail.
Ltac rbind_case_on m1 m2 nrm :=
  first [ match m1 with context [if ?b then _ else _] => rcase nrm b end
        | match m2 with context [if ?b then _ else _] => rcase nrm b end ].

(** A rewrite that makes the two sides' terms meet, for the files that need one ([Ltac rwalk_norm ::= ...]; it
    must make progress or fail). *)
Ltac rwalk_norm := fail.

(** One lockstep step: hypotheses, a return, [unr], a bind (a [gret] head binds its exact values; another head
    needs [rc], else it is walked at its result type's default relation), a case both sides make (on the same
    term, or on related states' fields), a [let]. *)
Ltac rwalk_step rc nrm :=
  first
  [ progress rhyp
  | progress simpl     (* reduces a projection of a setter, leaves bare setters folded *)
  | match goal with
    | |- context [in_avail (_ _ _)] => progress (autorewrite with gzu)
    | |- context [in_off (_ _ _)] => progress (autorewrite with gzu)
    | |- context [in_end (_ _ _)] => progress (autorewrite with gzu)
    end
  | progress rsync
  | rwalk_norm
  | progress (cbv beta iota)
  | match goal with
    | |- _ (gret _ _) (gret _ _) => rret
    | |- _ (gunr _) _ => runr
    | |- _ (gbind _ (gunr _) _) _ => let H := rh_of in apply (rh_unr_bind _ _ _ _ _ H)
    | |- _ (gbind _ (gbind _ _ _) _) _ => let H := rh_of in apply (rh_assoc1 _ _ _ _ _ H)
    | |- _ _ (gbind _ (gbind _ _ _) _) => let H := rh_of in apply (rh_assoc2 _ _ _ _ _ H)
    | |- _ (gbind _ (if ?b then _ else _) _) (gbind _ (if ?b then _ else _) _) => destruct b eqn:?
    | |- _ (gbind _ (match ?x with _ => _ end) _) (gbind _ (match ?x with _ => _ end) _) => destruct x eqn:?
    | |- _ (gbind _ (if ?b1 then _ else _) _) (gbind _ (if ?b2 then _ else _) _) => rcase2 nrm b1 b2
    | |- _ (gbind _ (match s_z (g_strm ?a) with _ => _ end) _) (gbind _ (match s_z (g_strm ?b) with _ => _ end) _) =>
        let Hz := fresh "Hz" in
        match goal with H : MRel.RG _ _ a b |- _ => pose proof (rg_z _ _ _ _ H) as Hz end;
        destruct (s_z (g_strm a)) eqn:?, (s_z (g_strm b)) eqn:?; cbn in Hz; try contradiction
    | |- _ (gbind _ (gret _ ?a) _) (gbind _ (gret _ ?b) _) =>
        let H := rh_of in
        apply (rh_bind _ _ _ _ _ H _ _ _ _ (fun x y => x = a /\ y = b));
        [apply (rh_ret _ _ _ _ _ H); split; reflexivity | intros ? ? [? ?]; subst]
    | |- _ (gbind _ ?m1 _) (gbind _ ?m2 _) =>
        let H := rh_of in
        first [ eapply (rh_bind _ _ _ _ _ H); [solve [rc] | intros ? ? ?]
              | rbind_case m1 m2 nrm
              | let R := rdef m1 m2 in apply (rh_bind _ _ _ _ _ H _ _ _ _ R); [| intros ? ? ?] ]
    | |- _ (if ?b then _ else _) (if ?b then _ else _) => destruct b eqn:?
    | |- _ (match ?x with _ => _ end) (match ?x with _ => _ end) => destruct x eqn:?
    | |- _ (match s_z (g_strm ?a) with _ => _ end) (match s_z (g_strm ?b) with _ => _ end) =>
        (* the zlib states of related handles: the same constructor, related contents *)
        let Hz := fresh "Hz" in
        match goal with H : MRel.RG _ _ a b |- _ => pose proof (rg_z _ _ _ _ H) as Hz end;
        destruct (s_z (g_strm a)) eqn:?, (s_z (g_strm b)) eqn:?; cbn in Hz; try contradiction
    | |- _ (if ?b1 then _ else _) (if ?b2 then _ else _) => rcase2 nrm b1 b2
    | |- _ (let _ := _ in _) _ => cbv zeta
    | |- _ _ (let _ := _ in _) => cbv zeta
    | |- _ ?m1 ?m2 =>
        (* a call in tail position: its rule, weakened to the goal's relation *)
        let H := rh_of in eapply (rh_mono _ _ _ _ _ H); [solve [rc] | intros ? ? ?]
    | |- _ ?m1 ?m2 =>
        (* a test inside a term both sides match on (a pair a test computes): case it *)
        match m1 with context [if ?b then _ else _] => rcase nrm b end
    | |- _ ?m1 ?m2 =>
        match m2 with context [if ?b then _ else _] => rcase nrm b end
    end
  ].
Ltac rwalk rc nrm := repeat (rwalk_step rc nrm).
Ltac nrm0 E := fail.
(** Fails, showing the goal, if any goal is left. *)
Ltac rdone := match goal with |- ?G => fail 0 "REMAINING" G end.
