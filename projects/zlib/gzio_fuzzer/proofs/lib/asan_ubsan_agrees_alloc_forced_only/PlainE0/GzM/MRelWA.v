(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MRel MRelO MRelW.
Import ListNotations.
Local Open Scope Z_scope.

(** The walk's arithmetic side goals (lengths, sizes, counters, offsets) are linear facts about the fields; the
    walk's boolean tests are in the context both as boolean equations and as propositions.  The arithmetic first
    runs without the boolean equations, the implications, the disjunctions and the negations, then as before. *)
Local Ltac wclear_split :=
  repeat match goal with
  | H : ?A -> ?B |- _ => lazymatch type of A with Prop => lazymatch type of B with Prop => clear H end end
  | H : _ \/ _ |- _ => clear H
  | H : ~ _ |- _ => clear H
  end.
Local Ltac wclear_bool := repeat match goal with H : @eq bool _ _ |- _ => clear H end.
Local Ltac wclear_impl :=
  repeat match goal with
  | H : ?A -> ?B |- _ => lazymatch type of A with Prop => lazymatch type of B with Prop => clear H end end
  end.
Local Ltac wlia_nb := first [ wclear_split; wclear_bool; lia | lia ].
Local Ltac rarith_pre :=
  rgzu_hyps; try (progress autorewrite with gzu); unfold UINT_MAX, INT_MAX, GZ_MAXPUT, GZ_READ, GZ_WRITE, GZ_NONE in *;
  rewrite ?MRelO.zlen_app, ?zlen_one in *; rwf; rbounds; simpl in *; rmul2; gsimp; try rsync; rpow;
  rewrite ?MRelO.zlen_app, ?zlen_one, ?zlen_cons, ?zlen_nil in *;
  unfold Z_NO_FLUSH, Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_FINISH, Z_BLOCK, Z_OK, Z_STREAM_END,
    Z_ERRNO, Z_STREAM_ERROR, Z_DATA_ERROR, Z_MEM_ERROR, Z_BUF_ERROR in *;
  repeat match goal with |- context [if ?b then _ else _] => destruct b eqn:? end.
Local Ltac rarith ::= rarith_pre; wlia_nb.
(** The arithmetic of an [ins _] leaf: without the implications and the boolean equations, then with the
    disjunctions and negations kept, then without the boolean equations only, then whole. *)
Local Ltac wlia_k1 := wclear_split; wclear_bool; lia.
Local Ltac wlia_k2 := wclear_impl; wclear_bool; lia.
Local Ltac wlia_k3 := wclear_bool; lia.
Local Ltac wlia_p := wclear_split; wclear_bool; lia. (** ... after specializing the implications whose premise that arithmetic shows: *) Local Ltac wlia_k2s := rspec_with wlia_p; wclear_split; wclear_bool; lia. Local Ltac wlia_ins := first [ wlia_k1 | wlia_k2 | wlia_k2s | wlia_k3 | lia ].
(** The equations of gzv rewrite [in_user], [ssig] and [soff] of a state a setter or [in_advance] built, and those of
    gzu [in_avail], [in_off] and [in_end] of such a state; a hypothesis with no such term is not changed by them, so
    the hypotheses with one are rewritten, then the goal (the form of [rgzu_hyps]). *)
Local Ltac rgzv_hyps :=
  repeat match goal with
  | H : context [in_user (_ _ _)] |- _ => progress autorewrite with gzv in H
  | H : context [ssig (_ _ _)] |- _ => progress autorewrite with gzv in H
  | H : context [soff (_ _ _)] |- _ => progress autorewrite with gzv in H
  end.
Local Ltac rgzv_all := rgzv_hyps; try (progress autorewrite with gzv).
Local Ltac rgzuv_hyps :=
  repeat match goal with
  | H : context [in_avail (_ _ _)] |- _ => progress autorewrite with gzu gzv in H
  | H : context [in_off (_ _ _)] |- _ => progress autorewrite with gzu gzv in H
  | H : context [in_end (_ _ _)] |- _ => progress autorewrite with gzu gzv in H
  | H : context [in_user (_ _ _)] |- _ => progress autorewrite with gzu gzv in H
  | H : context [ssig (_ _ _)] |- _ => progress autorewrite with gzu gzv in H
  | H : context [soff (_ _ _)] |- _ => progress autorewrite with gzu gzv in H
  end.
(** [rprem], [rprem2], [rnu] and [rins] with that rewriting; each closes its goal or fails. *)
Local Ltac rprem_r := first [ assumption | reflexivity
                            | unfold Z_OK, Z_NO_FLUSH, Z_FINISH, Z_BLOCK, Z_STREAM_ERROR, Z_ERRNO, Z_MEM_ERROR, Z_BUF_ERROR,
                                Z_DATA_ERROR in *; lia
                            | lazymatch goal with |- context [in_user _] => intros; rgzv_all; congruence end ].
Local Ltac rprem2_r := first [ rprem_r
                             | lazymatch goal with
                               | |- 0 < in_off _ => fail
                               | |- _ = -1 => fail
                               | |- _ = true => fail
                               | |- _ = false => fail
                               | |- in_user _ = true -> _ => fail
                               | _ => rarith
                               end ].
Local Ltac rnu_r :=
  match goal with |- in_user _ = false =>
    rnu_prep; rtests; rspec_with rprem2_r; rhyp; rmp;
    first [assumption | (rgzv_all; congruence)]
  end.
Local Ltac rins_r :=
  match goal with |- ins _ =>
    rnu_prep; rtests; rspec_with rprem2_r; rhyp; rmp;
    first [ assumption
          | rins_prep; unfold ins in *; rgzv_all; unfold ssig, soff, ubuf in *;
            repeat match goal with H : (_, _) = (_, _) |- _ => injection H; clear H; intros end;
            repeat match goal with H : _ |- _ => progress gsimp_in H end;
            gsimp; rarith ]
  end.
(** A write handle's [in_user _ = false] and [ins _] leaves: they follow from the stream equalities and the facts
    already in the context, mostly without specializing every implication of the context first; then with the
    implications whose premise is a hypothesis, an equation or a stream fact; the full rules run when that is not
    enough. *)
Local Ltac rnu_fast :=
  match goal with |- in_user _ = false =>
    rnu_prep; rtests; rhyp; rmp;
    first [assumption | (rgzv_all; congruence)]
  end.
Local Ltac rprem_c := first [ assumption | reflexivity
                            | lazymatch goal with |- context [in_user _] => intros; rgzv_all; congruence end ].
Local Ltac rnu_c :=
  match goal with |- in_user _ = false =>
    rnu_prep; rtests; rspec_with rprem_c; rhyp; rmp;
    first [assumption | (rgzv_all; congruence)]
  end.
Local Ltac rins_fast :=
  match goal with |- ins _ =>
    rnu_prep; rtests; rhyp; rmp;
    first [ assumption
          | rins_prep; unfold ins in *; rgzv_all; unfold ssig, soff, ubuf in *;
            repeat match goal with H : (_, _) = (_, _) |- _ => injection H; clear H; intros end;
            repeat match goal with H : _ |- _ => progress gsimp_in H end;
            gsimp; rarith_pre; wlia_ins ]
  end.
(** next_in in [in] at a state with input pending: from the context's facts as they stand, then with the
    implications whose premise is a hypothesis, an equation or a stream fact. *)
Local Ltac rnot_user_fast :=
  match goal with |- in_user ?g = false =>
    let E := fresh "E" in destruct (in_user g) eqn:E; [exfalso | reflexivity];
    rtests; rhyp; rmp; rarith
  end.
Local Ltac rnot_user_c :=
  match goal with |- in_user ?g = false =>
    let E := fresh "E" in destruct (in_user g) eqn:E; [exfalso | reflexivity];
    rtests; rspec_with rprem_c; rhyp; rmp; rarith
  end.
(** A premise: as [rprem2], with the arithmetic run on the context without implications, disjunctions, negations and boolean equations. *) Local Ltac rprem_s := first [ rprem_c | lazymatch goal with | |- 0 < in_off _ => fail | |- _ = -1 => fail | |- _ = true => fail | |- _ = false => fail | |- in_user _ = true -> _ => fail | _ => wlia_p end ]. Local Ltac rins_s := match goal with |- ins _ => rnu_prep; rtests; rspec_with rprem_s; rhyp; rmp; first [ assumption | rins_prep; unfold ins in *; rgzv_all; unfold ssig, soff, ubuf in *; repeat match goal with H : (_, _) = (_, _) |- _ => injection H; clear H; intros end; repeat match goal with H : _ |- _ => progress gsimp_in H end; gsimp; rarith_pre; wlia_ins ] end. Local Ltac rnot_user ::= first [ rnot_user_fast | rnot_user_c ].
Local Ltac rgW_ext ::= first [ ragree_put | rlen_put | ruser_long | rnone0 | rnu_fast | rnu_c | rnu_r | rnu | rins_fast | rins_s | rins_r | rins
                             | (progress gsimp; rarith) ].
Local Ltac rfin_with_e rgt :=
  cbn [fst snd]; first [ exact I | assumption | reflexivity
        | match goal with
          | |- Ro _ _ _ => unfold Ro; cbn [fst snd]; rfin_with_e rgt
          | |- Rgz _ _ _ => unfold Rgz; cbn [fst snd]; rfin_with_e rgt
          | |- Rprod _ _ _ _ => unfold Rprod; cbn [fst snd]; rfin_with_e rgt
          | |- Ropt _ _ _ => unfold Ropt; cbn [fst snd]; rfin_with_e rgt
          | |- MRel.RGo _ _ _ _ => unfold MRel.RGo; cbn [fst snd]; rfin_with_e rgt
          | |- _ /\ _ => split; rfin_with_e rgt
          | |- _ \/ _ =>
              first [ right; assumption | left; assumption | left; rfin_with_e rgt | right; rfin_with_e rgt
                    | match goal with H : _ \/ _ |- _ => destruct H as [H|H]; rfin_with_e rgt end
                    (* a result code the walker left open: its two cases *)
                    | match goal with H : ?r = -1 -> _ |- _ =>
                        lazymatch goal with
                        | _ : r = -1 |- _ => fail | _ : r <> -1 |- _ => fail
                        | _ => destruct (Z.eq_dec r (-1)); rmp; rfin_with_e rgt
                        end
                      end ]
          | |- _ -> _ => let Hi := fresh "Hi" in intro Hi; try (progress autorewrite with gzv in Hi); rmp; rfin_with_e rgt
          | |- MRel.RG _ _ _ _ => rgt
          | |- wkeep _ _ => unfold wkeep; rfin_with_e rgt
          | |- in_end _ = in_end _ =>
              first [ req | apply in_end_strm; req
                    | repeat match goal with H : strm_eq _ _ |- _ => unfold strm_eq in H end;
                      repeat match goal with H : g_strm ?a = g_strm ?x |- _ =>
                               apply in_end_strm in H; autorewrite with gzu in H end;
                      radv; rgzu_hyps; try (progress autorewrite with gzu); req ]
          | |- in_user _ = in_user _ =>
              first [ req
                    | repeat match goal with H : strm_eq _ _ |- _ => unfold strm_eq in H end;
                      repeat match goal with H : g_strm ?a = g_strm ?x |- _ =>
                               apply in_user_strm in H; autorewrite with gzu gzv in H end;
                      rgzuv_hyps; try (progress autorewrite with gzu gzv); req ]
          | |- ssig _ = ssig _ =>
              first [ req
                    | repeat match goal with H : strm_eq _ _ |- _ => unfold strm_eq in H end;
                      repeat match goal with H : g_strm ?a = g_strm ?x |- _ =>
                               apply ssig_strm in H; autorewrite with gzu gzv in H end;
                      rgzuv_hyps; try (progress autorewrite with gzu gzv); req ]
          | |- in_user _ = false =>
              first [req | rnu_fast | rnu_c | rnu_r | rnu | rarith | radv; req | exfalso; rarith | rleaf2 | rleaf_ext]
          | |- ins _ => first [req | rins_fast | rins_s | rins_r | rins | rarith | radv; req | exfalso; rarith | rleaf2 | rleaf_ext]
          | |- _ => first [req | rarith | radv; req | exfalso; rarith | rleaf2 | rleaf_ext]
          end ].
(** The finisher of MRelW1 with [rfin_with_e]. *)
Local Ltac rfinW_e := rtests; rmp; rfin_with_e ltac:(idtac; rgW).

(** gzsetparams after the pending seek as its own function ([gzsetparams_tail] unfolds gzsetparams into it by
    computation): its proof starts from the state the seek left. *)
Section STail.
Context {M : Type -> Type} {ptr DS IS : Type}.
Variable ops : gz_ops M ptr DS IS.
Variable gfuel : nat.
Local Notation G := (gzst ptr DS IS).
Local Notation ret := (gret ops).
Local Notation "' p <- m ;; k" := (gbind ops m (fun x => match x with p => k end))
  (at level 61, p pattern, m at next level, right associativity).

(** deflateParams with no input, as its own step: the walk binds its result to a variable (with the state written
    out in the continuation, the kernel's check of gzsetparams' proof took 265 s). *)
Definition gzs_params (ga : G) (level strategy : Z) : M (G * Z)%type :=
  match s_z (g_strm ga) with
  | ZDef d =>
      let '(d', outb, _) := gd_params ops d (s_aout (g_strm ga)) level strategy in
      ret (out_put outb (set_z (ZDef d') ga), 0)
  | _ => gunr ops
  end.

Definition gzs_tail (g1 : G) (level strategy : Z) : M (option G * Z)%type :=
  '(g2, r2) <-
    (if negb (g_size g1 =? 0) then
       '(ga, ra) <- (if negb (s_ain (g_strm g1) =? 0) then gz_comp ops gfuel g1 Z_BLOCK else ret (g1, 0)) ;;
       if ra =? -1 then ret (ga, -1) else gzs_params ga level strategy
     else ret (g1, 0)) ;;
  if r2 =? -1 then ret (Some g2, g_err g2)
  else ret (Some (set_strategy strategy (set_level level g2)), Z_OK).

(** zlib 1.4: the error is cleared before the tests on the parameters. *)
Lemma gzsetparams_tail : forall f level strategy, gzsetparams ops gfuel f level strategy =
  match f with
  | None => ret (None, Z_STREAM_ERROR)
  | Some g0 =>
      if not_writing g0 || negb (g_direct g0 =? 0) then ret (Some g0, Z_STREAM_ERROR)
      else
        gbind ops (gz_error ops g0 Z_OK None) (fun g =>
          if (level =? g_level g) && (strategy =? g_strategy g) then ret (Some g, Z_OK)
          else
            '(g1, r1) <- gz_seek_pending ops gfuel g ;;
            if r1 =? -1 then ret (Some g1, g_err g1)
            else gzs_tail g1 level strategy)
  end.
Proof. reflexivity. Qed.

End STail.

Arguments gzs_tail : simpl never.
Arguments gzs_params : simpl never.

Section API.
Context {M1 M2 : Type -> Type} {p1 p2 DS1 DS2 IS1 IS2 : Type}.
Context {ops1 : gz_ops M1 p1 DS1 IS1} {ops2 : gz_ops M2 p2 DS2 IS2}.
Context {RD : DS1 -> DS2 -> Prop} {RI : IS1 -> IS2 -> Prop}.
Context {RM : forall A B, (A -> B -> Prop) -> M1 A -> M2 B -> Prop}.
Arguments RM {A B}.
Variable RH : RelHyps ops1 ops2 RD RI (@RM).
Variable gfuel : nat.
Local Notation G1 := (gzst p1 DS1 IS1).
Local Notation G2 := (gzst p2 DS2 IS2).
Local Notation RG := (RG RD RI).
(** zlib 1.4: owed by a write handle only, on every exit: next_in points into [in]. *)
Local Notation IOK f :=
  (match f with
   | Some g => g_mode g = GZ_WRITE -> in_user g = false /\ ins g
   | None => True
   end).
(** gzflush's premise of 1.3.1 (nothing pending before a Z_FINISH); kept in its statement for GzM/MRelH, not needed
    at 1.4. *)
Local Notation A0 f := (match f with Some g => g_seek g = 0 /\ s_ain (g_strm g) = 0 | None => True end).
(** The courier's [HF] (GzM/MRelH): the mode is kept, and a read handle comes back unchanged. *)
Local Notation HF f f' :=
  (match f, f' with
   | Some g, Some g' => g_mode g' = g_mode g /\ (g_mode g = GZ_READ -> g' = g)
   | None, Some _ => False
   | _, None => True
   end).

(** A side goal about a state the walker built. *)
Local Ltac rsz := first [ rsideW | (gsimp; rarith) | rnu | rins ].

(** The calls the API makes, with their side goals. *)
Local Ltac rcA :=
  let H := rh_of in
  first [ match goal with |- _ (gz_error _ _ ?e _) _ =>
            let Hn := fresh "Hn" in assert (Hn : e <> Z_OK) by rerr_ne;
            eapply (R_gz_error_ne H); [rsideW | rsideW | rsideW | exact Hn]
          end
        | eapply (R_gz_error_f H); rsideW
        | eapply (R_gz_write RH gfuel); [rsideW | rsz | rsz | rsz | rsz | rsz]
        | eapply (R_gz_seek_pending RH gfuel); [rsideW | rsz]
        | eapply (R_gz_comp RH gfuel); rsz
        | eapply (R_gz_init RH); rsideW ].

(** A writer on [Some g1]: case [not_writing]; when writing, the mode is GZ_WRITE, so [IOK] gives where next_in
    points. *)
Local Ltac rwriting H HI :=
  match type of H with RG ?g1 ?g2 =>
    rewrite (not_writing_rg _ _ H);
    let Enw := fresh "Enw" in let EwM := fresh "EwM" in let EwE := fresh "EwE" in
    destruct (not_writing g1) eqn:Enw; cbv iota;
    [ | destruct (not_writing_false _ Enw) as [EwM EwE]; specialize (HI EwM);
        let HIu := fresh "HIu" in let HIi := fresh "HIi" in destruct HI as [HIu HIi] ]
  end.

Lemma R_gzfwrite : forall buf size nitems (f1 : option G1) (f2 : option G2), RGo RD RI f1 f2 -> IOK f1 ->
  (nitems * size) mod 2 ^ 64 <= zlen buf -> (nitems * size) mod 2 ^ 64 < 2 ^ 31 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ IOK (fst r1) /\ HF f1 (fst r1))
     (gzfwrite ops1 gfuel buf size nitems f1) (gzfwrite ops2 gfuel buf size nitems f2).
Proof.
  intros buf size nitems f1 f2 H HI Hl Hl31. unfold gzfwrite. destruct f1 as [g1|], f2 as [g2|]; try contradiction;
    cbn in H, HI.
  - rwriting H HI.
    + rwalk rcA nrm_W; try rfinW_e; rdone.
    + pose proof (Z.mod_pos_bound (nitems * size) (2 ^ 64) ltac:(lia)).
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      3: rwalk_step rcA nrm_W.
      3: rwalk_step rcA nrm_W.
      3: rwalk_step rcA nrm_W.
      3: rwalk_step rcA nrm_W.
      3: try rfinW_e; rdone.
      2: try rfinW_e; rdone.
      1: try rfinW_e; rdone.
  - rwalk rcA nrm_W; try rfinW_e; rdone.
Qed.

Lemma R_gzputs : forall (f1 : option G1) (f2 : option G2) s, RGo RD RI f1 f2 -> IOK f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ IOK (fst r1) /\ HF f1 (fst r1)) (gzputs ops1 gfuel f1 s) (gzputs ops2 gfuel f2 s).
Proof.
  intros f1 f2 s H HI. unfold gzputs. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, HI.
  - rwriting H HI.
    + rwalk rcA nrm_W; try rfinW_e; rdone.
    + pose proof (zlen_nonneg s).
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      3: try rfinW_e; rdone.
      2: try rfinW_e; rdone.
      1: try rfinW_e; rdone.
  - rwalk rcA nrm_W; try rfinW_e; rdone.
Qed.

Lemma R_gzputc : forall (f1 : option G1) (f2 : option G2) c, RGo RD RI f1 f2 -> IOK f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ IOK (fst r1) /\ HF f1 (fst r1)) (gzputc ops1 gfuel f1 c) (gzputc ops2 gfuel f2 c).
Proof.
  intros f1 f2 c H HI. unfold gzputc. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, HI.
  - rwriting H HI.
    + rwalk rcA nrm_W; try rfinW_e; rdone.
    + 1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      3: rwalk_step rcA nrm_W.
      3: rwalk_step rcA nrm_W.
      3: rwalk_step rcA nrm_W.
      3: rwalk_step rcA nrm_W.
      3: rwalk_step rcA nrm_W.
      4: rwalk_step rcA nrm_W.
      4: rwalk_step rcA nrm_W.
      4: rwalk_step rcA nrm_W.
      4: rwalk_step rcA nrm_W.
      4: rwalk_step rcA nrm_W.
      5: rwalk_step rcA nrm_W.
      5: rwalk_step rcA nrm_W.
      5: rwalk_step rcA nrm_W.
      5: rwalk_step rcA nrm_W.
      5: rwalk_step rcA nrm_W.
      7: rwalk_step rcA nrm_W.
      7: rwalk_step rcA nrm_W.
      7: rwalk_step rcA nrm_W.
      7: rwalk_step rcA nrm_W.
      7: rwalk_step rcA nrm_W.
      8: try rfinW_e; rdone.
      7: try rfinW_e; rdone.
      6: try rfinW_e; rdone.
      5: try rfinW_e; rdone.
      4: try rfinW_e; rdone.
      3: try rfinW_e; rdone.
      2: try rfinW_e; rdone.
      1: try rfinW_e; rdone.
  - rwalk rcA nrm_W; try rfinW_e; rdone.
Qed.

(** gzflush: the pending seek, then gz_comp at the caller's flush.  (The premise of the invariant in the post is
    1.3.1's; at 1.4 the invariant holds on every exit.) *)
Lemma R_gzflush : forall (f1 : option G1) (f2 : option G2) flush, RGo RD RI f1 f2 -> IOK f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ ((flush <> Z_FINISH \/ A0 f1) -> IOK (fst r1)) /\ HF f1 (fst r1))
     (gzflush ops1 gfuel f1 flush) (gzflush ops2 gfuel f2 flush).
Proof.
  intros f1 f2 flush H HI. unfold gzflush. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, HI.
  - rwriting H HI.
    + rwalk rcA nrm_W; try rfinW_e; rdone.
    + 1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      1: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      2: rwalk_step rcA nrm_W.
      3: rwalk_step rcA nrm_W.
      3: rwalk_step rcA nrm_W.
      3: rwalk_step rcA nrm_W.
      3: rwalk_step rcA nrm_W.
      3: rwalk_step rcA nrm_W.
      3: try rfinW_e; rdone.
      2: try rfinW_e; rdone.
      1: try rfinW_e; rdone.
  - rwalk rcA nrm_W; try rfinW_e; rdone.
Qed.

(** deflateParams' result, a bind head the walker cannot relate by a rule: through RelHyps' rh_d_params. *)
Ltac rbind_case m1 m2 nrm ::= first [rbind_case_on m1 m2 nrm | rparams].

(** deflateParams with no input: the stream's input and next_in kept, the code 0. *)
Lemma R_gzs_params : forall (g1 : G1) (g2 : G2) level strategy, RG g1 g2 ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ snd r1 = 0 /\ g_mode (fst r1) = g_mode g1 /\ in_user (fst r1) = in_user g1
                   /\ (ins g1 -> ins (fst r1)))
     (gzs_params ops1 g1 level strategy) (gzs_params ops2 g2 level strategy).
Proof.
  intros g1 g2 level strategy H. unfold gzs_params.
  rwalk rcA nrm_W.
  all: try rparams.
  all: rwalk rcA nrm_W; try rfinW_e; rdone.
Qed.

(** gzsetparams after the pending seek: the pending input compressed with the old parameters (Z_BLOCK), then
    deflateParams with no input. *)
Local Ltac rcST := first [rcA | eapply R_gzs_params; rsideW].
Lemma R_gzs_tail : forall (g1 : G1) (g2 : G2) level strategy, RG g1 g2 -> g_mode g1 = GZ_WRITE ->
  in_user g1 = false -> ins g1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ IOK (fst r1) /\ match fst r1 with Some h => g_mode h = GZ_WRITE | None => False end)
     (gzs_tail ops1 gfuel g1 level strategy) (gzs_tail ops2 gfuel g2 level strategy).
Proof.
  intros g1 g2 level strategy H Hm Hnu HI. unfold gzs_tail.
  1: rwalk_step rcST nrm_W.
  1: rwalk_step rcST nrm_W.
  1: rwalk_step rcST nrm_W.
  1: rwalk_step rcST nrm_W.
  1: rwalk_step rcST nrm_W.
  1: rwalk_step rcST nrm_W.
  1: rwalk_step rcST nrm_W.
  1: rwalk_step rcST nrm_W.
  1: rwalk_step rcST nrm_W.
  1: rwalk_step rcST nrm_W.
  1: rwalk_step rcST nrm_W.
  1: rwalk_step rcST nrm_W.
  1: rwalk_step rcST nrm_W.
  2: rwalk_step rcST nrm_W.
  2: rwalk_step rcST nrm_W.
  2: rwalk_step rcST nrm_W.
  2: rwalk_step rcST nrm_W.
  2: rwalk_step rcST nrm_W.
  2: rwalk_step rcST nrm_W.
  3: rwalk_step rcST nrm_W.
  3: rwalk_step rcST nrm_W.
  4: rwalk_step rcST nrm_W.
  4: rwalk_step rcST nrm_W.
  4: rwalk_step rcST nrm_W.
  4: rwalk_step rcST nrm_W.
  4: rwalk_step rcST nrm_W.
  4: rwalk_step rcST nrm_W.
  4: rwalk_step rcST nrm_W.
  4: rwalk_step rcST nrm_W.
  5: rwalk_step rcST nrm_W.
  5: rwalk_step rcST nrm_W.
  6: rwalk_step rcST nrm_W.
  6: rwalk_step rcST nrm_W.
  6: rwalk_step rcST nrm_W.
  6: rwalk_step rcST nrm_W.
  6: try rfinW; rdone.
  5: try rfinW; rdone.
  4: try rfinW; rdone.
  3: try rfinW; rdone.
  2: try rfinW; rdone.
  1: try rfinW; rdone.
Qed.

(** gzsetparams: the tests, the pending seek, then its tail. *)
Local Ltac rcSP := first [ rcA | eapply R_gzs_tail; [rsideW | first [req | rarith] | rsz | rsz] ].
Lemma R_gzsetparams : forall (f1 : option G1) (f2 : option G2) level strategy, RGo RD RI f1 f2 -> IOK f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ IOK (fst r1) /\ HF f1 (fst r1))
     (gzsetparams ops1 gfuel f1 level strategy) (gzsetparams ops2 gfuel f2 level strategy).
Proof.
  intros f1 f2 level strategy H HI. rewrite (gzsetparams_tail ops1), (gzsetparams_tail ops2).
  destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, HI.
  - rwriting H HI.
    + rwalk rcA nrm_W; try rfinW_e; rdone.
    + 1: rwalk_step rcSP nrm_W.
      1: rwalk_step rcSP nrm_W.
      1: rwalk_step rcSP nrm_W.
      1: rwalk_step rcSP nrm_W.
      1: rwalk_step rcSP nrm_W.
      2: rwalk_step rcSP nrm_W.
      2: rwalk_step rcSP nrm_W.
      2: rwalk_step rcSP nrm_W.
      2: rwalk_step rcSP nrm_W.
      2: rwalk_step rcSP nrm_W.
      2: rwalk_step rcSP nrm_W.
      3: rwalk_step rcSP nrm_W.
      3: rwalk_step rcSP nrm_W.
      3: rwalk_step rcSP nrm_W.
      3: rwalk_step rcSP nrm_W.
      3: rwalk_step rcSP nrm_W.
      3: rwalk_step rcSP nrm_W.
      4: rwalk_step rcSP nrm_W.
      4: rwalk_step rcSP nrm_W.
      4: rwalk_step rcSP nrm_W.
      4: try rfinW_e; rdone.
      3: try rfinW_e; rdone.
      2: try rfinW_e; rdone.
      1: try rfinW_e; rdone.
  - rwalk rcA nrm_W; try rfinW_e; rdone.
Qed.

(** gzclose_w: the pending seek, the last member (Z_FINISH), deflateEnd, the frees and the close.  The handle is
    gone, so only the codes are related. *)
Local Ltac rcCW := first [rcA | rc_O].
Lemma R_gzclose_w : forall (f1 : option G1) (f2 : option G2), RGo RD RI f1 f2 ->
  RM (Ro RG) (gzclose_w ops1 gfuel f1) (gzclose_w ops2 gfuel f2).
Proof.
  intros f1 f2 H. unfold gzclose_w. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H.
  - 1: rwalk_step rcCW nrm_W.
    1: rwalk_step rcCW nrm_W.
    1: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    2: rwalk_step rcCW nrm_W.
    3: rwalk_step rcCW nrm_W.
    5: rwalk_step rcCW nrm_W.
    6: rwalk_step rcCW nrm_W.
    6: rwalk_step rcCW nrm_W.
    6: rwalk_step rcCW nrm_W.
    6: rwalk_step rcCW nrm_W.
    6: rwalk_step rcCW nrm_W.
    6: rwalk_step rcCW nrm_W.
    6: rwalk_step rcCW nrm_W.
    6: rwalk_step rcCW nrm_W.
    6: rwalk_step rcCW nrm_W.
    6: rwalk_step rcCW nrm_W.
    6: rwalk_step rcCW nrm_W.
    6: rwalk_step rcCW nrm_W.
    6: rwalk_step rcCW nrm_W.
    6: rwalk_step rcCW nrm_W.
    6: rwalk_step rcCW nrm_W.
    6: rwalk_step rcCW nrm_W.
    7: rwalk_step rcCW nrm_W.
    9: rwalk_step rcCW nrm_W.
    10: rwalk_step rcCW nrm_W.
    10: rwalk_step rcCW nrm_W.
    10: rwalk_step rcCW nrm_W.
    10: rwalk_step rcCW nrm_W.
    10: rwalk_step rcCW nrm_W.
    10: rwalk_step rcCW nrm_W.
    10: rwalk_step rcCW nrm_W.
    10: rwalk_step rcCW nrm_W.
    10: rwalk_step rcCW nrm_W.
    10: rwalk_step rcCW nrm_W.
    10: rwalk_step rcCW nrm_W.
    10: rwalk_step rcCW nrm_W.
    10: rwalk_step rcCW nrm_W.
    11: rwalk_step rcCW nrm_W.
    13: rwalk_step rcCW nrm_W.
    13: try rfinW; rdone.
    12: try rfinW; rdone.
    11: try rfinW; rdone.
    10: try rfinW; rdone.
    9: try rfinW; rdone.
    8: try rfinW; rdone.
    7: try rfinW; rdone.
    6: try rfinW; rdone.
    5: try rfinW; rdone.
    4: try rfinW; rdone.
    3: try rfinW; rdone.
    2: try rfinW; rdone.
    1: try rfinW; rdone.
  - rwalk ltac:(first [rcA | rc_O]) nrm_W; try rfinW_e; rdone.
Qed.

End API.
