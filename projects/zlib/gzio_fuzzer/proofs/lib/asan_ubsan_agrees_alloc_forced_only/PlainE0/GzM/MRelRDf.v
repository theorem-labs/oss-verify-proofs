(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MRel MRelU MRelO MRelW MRelR0.
Import ListNotations.
Local Open Scope Z_scope.

(** The last part of [DFR] at the loop's exits: what x.have became is what it was or 0.  It holds by a hypothesis,
    by reflexivity, or from the two such facts that link the exit state to the loop's start through one middle
    state; only those two facts are needed for it. *)
Local Ltac rdfr_have :=
  lazymatch goal with
  | |- x_have (g_x ?a) = x_have (g_x ?g) \/ x_have (g_x ?a) = 0 =>
      first [ assumption
            | left; reflexivity
            | match goal with
              | H1 : x_have (g_x a) = x_have (g_x ?m) \/ x_have (g_x a) = 0,
                H2 : x_have (g_x ?m) = x_have (g_x g) \/ x_have (g_x ?m) = 0 |- _ =>
                  clear - H1 H2; lia
              end ]
  end.
Local Ltac rfinK ::= rtests; rmp; cbv beta; cbn [fst snd];
  repeat match goal with |- _ /\ _ => split end;
  first [ rdfr_have | rnrR | rkR | rfinR | rfinL ].
(** The same finisher in two parts: the prefix leaves one goal per conjunct of the exit's relation, and each such
    goal is then closed on its own. *)
Local Ltac rfinK_pre := rtests; rmp; cbv beta; cbn [fst snd];
  repeat match goal with |- _ /\ _ => split end.
Local Ltac rfinK_alt := first [ rdfr_have | rnrR | rkR | rfinR | rfinL ].
(** The lengths, sizes and counters of the exits are linear facts about the fields; the walk's boolean tests are
    also in the context as propositions, so the arithmetic first runs without the boolean equations (and without
    the implications, disjunctions and negations), then as before. *)
Local Ltac rclear_bool := repeat match goal with H : @eq bool _ _ |- _ => clear H end.
Local Ltac rlia_nb := first [ rclear_split; rclear_bool; lia | lia ].
Local Ltac rlia ::= first [ rclear_split; rclear_bool; lia | rclear_split; lia | lia ].
Local Ltac rarith ::=
  rgzu_hyps; try (progress autorewrite with gzu); unfold UINT_MAX, INT_MAX, GZ_MAXPUT, GZ_READ, GZ_WRITE, GZ_NONE in *;
  rewrite ?MRelO.zlen_app, ?zlen_one in *; rwf; rbounds; simpl in *; rmul2; gsimp; try rsync; rpow;
  rewrite ?MRelO.zlen_app, ?zlen_one, ?zlen_cons, ?zlen_nil in *;
  unfold Z_NO_FLUSH, Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_FINISH, Z_BLOCK, Z_OK, Z_STREAM_END,
    Z_ERRNO, Z_STREAM_ERROR, Z_DATA_ERROR, Z_MEM_ERROR, Z_BUF_ERROR in *;
  repeat match goal with |- context [if ?b then _ else _] => destruct b eqn:? end;
  rlia_nb.
(** [RK] of an exit state: its premises [0 < _] are arithmetic on the fields, first without the boolean tests.
    The result relation's leaves: an inequality or an equation that an implication of the context concludes is
    tried right after the equations, before the plain arithmetic. *)
Local Ltac rkR ::=
  first [ assumption
        | unfold RK, ilen, olen, nodef, infsz, hsz in *; rtests;
          repeat match goal with H : _ /\ _ |- _ => destruct H end;
          unfold strm_eq in *; gsimp;
          do 4 (try match goal with H : g_strm ?a = _ |- context [g_strm ?a] => progress rewrite H end);
          do 6 (try match goal with
                    | H : g_in ?a = _ |- context [g_in ?a] => progress rewrite H
                    | H : g_out ?a = _ |- context [g_out ?a] => progress rewrite H
                    | H : g_size ?a = _ |- context [g_size ?a] => progress rewrite H
                    | H : g_how ?a = _ |- context [g_how ?a] => progress rewrite H
                    end);
          refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))));
          [ gsimp; intros ?Hs;
            repeat match goal with H : 0 < _ -> _ |- _ =>
              specialize (H ltac:(first [assumption | (rclear_split; rclear_bool; rwf; lia) | (rclear_split; rwf; lia)])) end;
            rwf; rewrite ?length_lput in *; rlen
          | gsimp; intros ?Hs;
            repeat match goal with H : 0 < _ -> _ |- _ =>
              specialize (H ltac:(first [assumption | (rclear_split; rclear_bool; rwf; lia) | (rclear_split; rwf; lia)])) end;
            rwf; rewrite ?length_lput in *; rlen
          | gsimp; intros ?d ?Ed; first [ discriminate
                                        | match goal with H : forall _, _ <> ZDef _ |- _ => exact (H _ Ed) end ]
          | first [ assumption
                  | (autorewrite with gzv;
                     first [ reflexivity | assumption
                           | match goal with H : g_strm ?a = _ |- in_user ?a = _ =>
                               rewrite (in_user_strm _ _ H); autorewrite with gzv; first [reflexivity | assumption] end ])
                  | (unfold in_user in *; gsimp;
                     do 4 (try match goal with H : g_strm ?a = _ |- context [g_strm ?a] => progress rewrite H end);
                     gsimp; first [reflexivity | assumption]) ]
          | gsimp; intros ?i ?Ei; first [ match goal with H : forall _, _ = ZInf _ -> _ |- _ => eapply H; eassumption end
                                        | match goal with H : forall _, _ = ZInf _ -> _ |- _ =>
                                            pose proof (H _ Ei); rwf; rlia end
                                        | match goal with H : forall _, s_z (g_strm ?x) = ZInf _ -> _,
                                                          E : s_z (g_strm ?x) = ZInf _ |- _ =>
                                            pose proof (H _ E); rwf; rlia end
                                        | (rwf; rlia)
                                        | exfalso; match goal with H : forall _, _ = ZInf _ -> _ |- _ =>
                                            specialize (H _ Ei); rwf; rlia end ]
          | gsimp; intros ?Hn; first [ (exfalso; apply Hn; reflexivity)
                                     | match goal with H : g_how _ <> LOOK -> _ |- _ =>
                                         pose proof (H ltac:(first [exact Hn | (intros ?; apply Hn; congruence)]));
                                         rwf; rlia end
                                     | (rwf; rlia) ]
          | (* zlib 1.4: not stalled; by computation, a hypothesis, or gz_error's / gz_load's frame *)
            gsimp; first [ reflexivity | assumption | congruence
                         | (repeat match goal with H : context [g_again (_ _)] |- _ => progress gsimp_in H end;
                            congruence) ] ] ].
Local Ltac rfin_with rgt ::=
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
          | |- _ => first [req | rleaf2 | rarith | radv; req | exfalso; rarith | rleaf_ext]
          end ].
Section ReadDf.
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

(** MRelR0's section-local call tactics, with its lemmas' section arguments. *)
Local Ltac rcRk :=
  first [ match goal with |- _ (gz_error _ _ ?e _) _ =>
            let Hn := fresh "Hn" in assert (Hn : e <> Z_OK) by rerr_ne;
            eapply (R_gz_error_kne RH); [rsideR | rsideR | rsideR | exact Hn]
          end
        | eapply (R_gz_error_kf RH); rsideR
        | rcR0 ].
Local Ltac rcR1 :=
  first [ eapply (W_fresh_len RH); rsideR | rcRk | eapply (R_gz_avail RH gfuel); [rsideR | rkR | rsideR] ].

(** inflate's bind (the walker stops at it: no default relation at its result type), then 1.4's junk test cased
    (the same test on both sides once the fields are read off the plain state). *)
Local Ltac rinfl14 :=
  match goal with
  | |- _ (gbind _ (gi_inflate _ _ _ _) _) (gbind _ (gi_inflate _ _ _ _) _) =>
      eapply (rh_bind _ _ _ _ _ RH);
      [ eapply (W_inflate RH); [ eassumption | first [reflexivity | req] | first [reflexivity | req] ]
      | intros ? ? ? ];
      rhyp; cbv beta iota zeta; simpl; try rsync;
      try (match goal with |- context [if ?c then set_junk 0 ?x else ?x] => destruct c eqn:? end)
  end.

(** What the inflate loop keeps: avail_out goes down and stays non-negative; to [out], next_out moves up by what
    avail_out lost; x.have is kept or dropped to 0 (by gz_error). *)
Local Notation DFR user g h := (0 <= s_aout (g_strm h) <= s_aout (g_strm g)
  /\ (user = false -> s_nout (g_strm h) + s_aout (g_strm h) = s_nout (g_strm g) + s_aout (g_strm g))
  /\ (x_have (g_x h) = x_have (g_x g) \/ x_have (g_x h) = 0)).

Local Notation RDL g1 user := (fun r1 r2 => Rprod (Rprod RG eq) eq r1 r2 /\ RK (fst (fst r1))
  /\ g_mode (fst (fst r1)) = g_mode g1 /\ g_size (fst (fst r1)) = g_size g1
  /\ DFR user g1 (fst (fst r1))).

(** The inflate loop of gz_decomp, to [out] (user = false). *)
Lemma R_gz_decomp_loop_f : forall n (g1 : G1) (g2 : G2) acc had rprev, RG g1 g2 -> RK g1 -> g_mode g1 = GZ_READ ->
  0 <= s_aout (g_strm g1) ->
  RM (RDL g1 false) (gz_decomp_loop ops1 gfuel n g1 false acc had rprev)
     (gz_decomp_loop ops2 gfuel n g2 false acc had rprev).
Proof using RH.
  induction n as [|n IH]; intros g1 g2 acc had rprev H K Hm Ha; cbn [gz_decomp_loop].
  - runr.
  - 1: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    1: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    1: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    1: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    1: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    1: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    1: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    1: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    1: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    2: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    2: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    2: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    2: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    2: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    2: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    3: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    3: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    3: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    4: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    4: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    4: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    4: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    6: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    6: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    6: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    7: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    7: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    7: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    7: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    7: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    all: try rinfl14.
    9: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    9: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    9: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    9: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    9: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    9: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    9: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    9: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    10: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    10: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    10: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    10: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    10: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    10: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    11: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    11: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    11: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    11: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    12: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    12: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    12: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    12: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    12: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    13: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    13: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    13: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    13: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    14: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    14: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    8: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    8: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    8: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    8: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    8: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    8: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    8: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    8: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    9: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    9: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    9: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    9: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    9: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    9: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    10: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    10: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    10: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    10: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    10: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    10: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    11: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    11: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    11: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    11: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    12: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    12: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    6: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    6: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    6: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    6: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    6: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    6: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    7: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    7: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    7: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    7: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    8: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    8: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    8: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    8: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    8: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    9: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    9: let H := rh_of in eapply (rh_mono _ _ _ _ _ H).
    9: eapply IH.
    9: rsideR.
    9: rkR.
    9: rsideR.
    9: rsideR.
    9: intros ? ? ?.
    9: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    9: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    10: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    10: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    4: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    4: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    4: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    4: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    4: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    4: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    4: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    4: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    5: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    6: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    6: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    6: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    6: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    6: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    6: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    7: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    7: let H := rh_of in eapply (rh_mono _ _ _ _ _ H).
    7: eapply IH.
    7: rsideR.
    7: rkR.
    7: rsideR.
    7: rsideR.
    7: intros ? ? ?.
    7: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    7: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    8: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    8: rwalk_step ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_pre.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    1: rfinK_alt.
    all: rdbg.
Qed.

End ReadDf.
