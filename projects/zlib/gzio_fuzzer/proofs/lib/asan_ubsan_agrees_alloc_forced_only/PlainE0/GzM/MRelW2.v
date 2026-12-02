(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MRel MRelO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MRelW1.
Import ListNotations.
Local Open Scope Z_scope.

(** The walk's arithmetic side goals (lengths, sizes, counters, offsets) are linear facts about the fields; the
    walk's boolean tests are in the context both as boolean equations and as propositions.  The helpers below
    clear the implications, the disjunctions and the negations, or the boolean equations, for the arithmetic. *)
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
Local Ltac rarith_pre :=
  rgzu_hyps; try (progress autorewrite with gzu); unfold UINT_MAX, INT_MAX, GZ_MAXPUT, GZ_READ, GZ_WRITE, GZ_NONE in *;
  rewrite ?MRelO.zlen_app, ?zlen_one in *; rwf; rbounds; simpl in *; rmul2; gsimp; try rsync; rpow;
  rewrite ?MRelO.zlen_app, ?zlen_one, ?zlen_cons, ?zlen_nil in *;
  unfold Z_NO_FLUSH, Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_FINISH, Z_BLOCK, Z_OK, Z_STREAM_END,
    Z_ERRNO, Z_STREAM_ERROR, Z_DATA_ERROR, Z_MEM_ERROR, Z_BUF_ERROR in *;
  repeat match goal with |- context [if ?b then _ else _] => destruct b eqn:? end.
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
    implications whose premise is a hypothesis, an equation or a stream fact, then as before. *)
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
Local Ltac rnot_user_full :=
  match goal with |- in_user ?g = false =>
    let E := fresh "E" in destruct (in_user g) eqn:E; [exfalso | reflexivity];
    rtests; rspec_with rprem2; rhyp; rmp; rarith
  end.
(** A premise: as [rprem2], with the arithmetic run on the context without implications, disjunctions, negations and boolean equations. *) Local Ltac rprem_s := first [ rprem_c | lazymatch goal with | |- 0 < in_off _ => fail | |- _ = -1 => fail | |- _ = true => fail | |- _ = false => fail | |- in_user _ = true -> _ => fail | _ => wlia_p end ]. Local Ltac rins_s := match goal with |- ins _ => rnu_prep; rtests; rspec_with rprem_s; rhyp; rmp; first [ assumption | rins_prep; unfold ins in *; rgzv_all; unfold ssig, soff, ubuf in *; repeat match goal with H : (_, _) = (_, _) |- _ => injection H; clear H; intros end; repeat match goal with H : _ |- _ => progress gsimp_in H end; gsimp; rarith_pre; wlia_ins ] end. Local Ltac rnot_user ::= first [ rnot_user_fast | rnot_user_c | rnot_user_full ].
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
(** The walk's arithmetic side goals by the graded contexts of an [ins _] leaf: without the implications, disjunctions,
    negations and boolean equations; without the implications and boolean equations; with the implications whose
    premise that arithmetic shows specialized; without the boolean equations; then the whole context. *)
Local Ltac rarith ::= rarith_pre; wlia_ins.
Section Write.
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

(** next_in points into a caller's buffer only with no input pending (true between API calls: gz_write's large
    writes end with deflate having used all of it).  Small writes need it: they append at next_in + avail_in. *)
Local Notation UOK g := (in_user g = true -> s_ain (g_strm g) = 0).
(** ... and input pending in [in] starts at its start (gzprintf compresses [in]'s first [size] bytes and moves the
    rest down from [in + size]).  A gz_comp short of Z_FINISH leaves no input pending, so the next write resets
    next_in to [in]; only a failed one leaves next_in past the start with input after it. *)
Local Notation ZOK g := (zok g).

(** The calls rules so far, with their side goals. *)
Local Ltac rcW0 :=
  let H := rh_of in
  first [ apply (rh_free _ _ _ _ _ H) | apply (rh_i_init2 _ _ _ _ _ H)
        | eapply (W_malloc H); rsideW | eapply (W_fresh H); rsideW | eapply (W_write H); rsideW
        | eapply (W_lseek H); rsideW | eapply (W_close H); rsideW | eapply (W_d_init2 H); rsideW
        | apply (rh_d_end _ _ _ _ _ H); assumption | apply (rh_i_end _ _ _ _ _ H); assumption
        | eapply (R_c_write H); rsideW | eapply (R_c_read H); rsideW | eapply (R_c_lseek H); rsideW
        | eapply (R_c_close H); rsideW | eapply (R_c_open H); rsideW
        | match goal with |- _ (gz_error _ _ ?e _) _ =>
            let Hn := fresh "Hn" in assert (Hn : e <> Z_OK) by rerr_ne;
            eapply (R_gz_error_ne H); [rsideW | rsideW | rsideW | exact Hn]
          end
        | eapply (R_gz_error_f H); rsideW | eapply (R_gz_reset H); rsideW ].

Local Ltac rcW1 :=
  first [rcW0 | eapply (R_gz_init RH); rsideW | eapply (R_gz_comp_nf RH gfuel); rsideW
        | eapply (R_gz_comp RH gfuel); rsideW].

(** zlib 1.4: a side goal about a state the walker built (a setter chain over a call's result): the rule's own
    solver first, then the setters reduced and arithmetic. *)
Local Ltac rsz := first [ rsideW | (gsimp; rarith) | (autorewrite with gzu gzv; gsimp; rarith) | rnu_fast | rnu_c | rnu_r | rnu | rins_fast | rins_s | rins_r | rins ].

(** zlib 1.4: after a gz_comp that did not fail, nothing is pending (wherever next_in points). *)
Local Ltac rain0 :=
  repeat match goal with
  | HC : zlen (in_avail ?a) = 0, HR : MRel.RG _ _ ?a _ |- _ =>
      lazymatch goal with _ : s_ain (g_strm a) = 0 |- _ => fail | _ => idtac end;
      pose proof (ain_of_avail0 a (rg_wf _ _ _ _ HR) HC)
  end.

(** [zin] of a setter chain over a state whose [in] the context names. *)
Local Ltac rzin14 :=
  unfold zin in *; let i := fresh "i" in let Hi := fresh "Hi" in intros i Hi; gsimp;
  do 6 (try match goal with H : g_in ?a = _ |- context [g_in ?a] => rewrite H end);
  simpl;
  first [ apply nth_lput_zrep0; lia
        | match goal with Zh : forall j, _ -> nth j (b_data (g_in ?x)) 0 = 0 |- nth _ (b_data (g_in ?x)) 0 = 0 =>
            apply Zh; lia end ].

(** gz_zero's loop: zeros at the start of [in] (written in the first round, reused after: gz_comp keeps [in] and
    the pending skip, so a later round's chunk is no longer than the first's). *)
Lemma R_gz_zero_loop : forall n (g1 : G1) (g2 : G2) first kb, RG g1 g2 -> g_mode g1 <> GZ_READ ->
  0 < g_size g1 -> (first = false -> Z.min (g_size g1) (g_skip g1) <= kb /\ zin g1 kb /\ zin g2 kb) ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ g_mode (fst r1) = g_mode g1 /\ (snd r1 <> -1 -> UOK g1 -> UOK (fst r1))
                   /\ (snd r1 = -1 -> g_err (fst r1) <> Z_OK) /\ g_size (fst r1) = g_size g1
                   /\ (snd r1 <> -1 -> ZOK g1 -> ZOK (fst r1)) /\ in_user (fst r1) = false /\ ins (fst r1))
     (gz_zero_loop ops1 gfuel n g1 first) (gz_zero_loop ops2 gfuel n g2 first).
Proof.
  induction n as [|n IH]; intros g1 g2 first kb H Hm Hs Hz; cbn [gz_zero_loop].
  - runr.
  - destruct first.
    + rwalk rcW1 nrm_W.
      all: repeat match goal with Hc : g_size _ <> 0 -> _ |- _ => specialize (Hc ltac:(simpl; lia)) end; rhyp.
      all: rtests; rmp; rhyp; rain0.
      6: try (eapply (rh_mono _ _ _ _ _ RH);
                [ first [ eapply (IH _ _ _ (g_size g1));
                          [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]]
                        | eapply (IH _ _ _ (g_skip g1));
                          [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]] ]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      5: try (eapply (rh_mono _ _ _ _ _ RH);
                [ first [ eapply (IH _ _ _ (g_size g1));
                          [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]]
                        | eapply (IH _ _ _ (g_skip g1));
                          [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]] ]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      4: try (eapply (rh_mono _ _ _ _ _ RH);
                [ first [ eapply (IH _ _ _ (g_size g1));
                          [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]]
                        | eapply (IH _ _ _ (g_skip g1));
                          [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]] ]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      3: try (eapply (rh_mono _ _ _ _ _ RH);
                [ first [ eapply (IH _ _ _ (g_size g1));
                          [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]]
                        | eapply (IH _ _ _ (g_skip g1));
                          [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]] ]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      2: try (eapply (rh_mono _ _ _ _ _ RH);
                [ first [ eapply (IH _ _ _ (g_size g1));
                          [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]]
                        | eapply (IH _ _ _ (g_skip g1));
                          [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]] ]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      1: try (eapply (rh_mono _ _ _ _ _ RH);
                [ first [ eapply (IH _ _ _ (g_size g1));
                          [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]]
                        | eapply (IH _ _ _ (g_skip g1));
                          [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]] ]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      4: try rfinW_e; rdone.
      3: try rfinW_e; rdone.
      2: try rfinW_e; rdone.
      1: try rfinW_e; rdone.
    + destruct (Hz eq_refl) as (Hk & Z1 & Z2).
      rwalk rcW1 nrm_W.
      all: repeat match goal with Hc : g_size _ <> 0 -> _ |- _ => specialize (Hc ltac:(simpl; lia)) end; rhyp.
      all: rtests; rmp; rhyp; rain0.
      6: try (eapply (rh_mono _ _ _ _ _ RH);
                [ eapply (IH _ _ _ kb); [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      5: try (eapply (rh_mono _ _ _ _ _ RH);
                [ eapply (IH _ _ _ kb); [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      4: try (eapply (rh_mono _ _ _ _ _ RH);
                [ eapply (IH _ _ _ kb); [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      3: try (eapply (rh_mono _ _ _ _ _ RH);
                [ eapply (IH _ _ _ kb); [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      2: try (eapply (rh_mono _ _ _ _ _ RH);
                [ eapply (IH _ _ _ kb); [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      1: try (eapply (rh_mono _ _ _ _ _ RH);
                [ eapply (IH _ _ _ kb); [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      4: try rfinW_e; rdone.
      3: try rfinW_e; rdone.
      2: try rfinW_e; rdone.
      1: try rfinW_e; rdone.
Qed.

(** gz_zero: allocate if nothing is, compress what is pending, then the zeros. *)
Lemma R_gz_zero : forall (g1 : G1) (g2 : G2), RG g1 g2 -> g_mode g1 <> GZ_READ ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ g_mode (fst r1) = g_mode g1 /\ (snd r1 <> -1 -> UOK g1 -> UOK (fst r1))
                   /\ (snd r1 = -1 -> g_err (fst r1) <> Z_OK) /\ (g_size g1 <> 0 -> g_size (fst r1) = g_size g1)
                   /\ (snd r1 <> -1 -> ZOK g1 -> ZOK (fst r1))
                   /\ (in_user g1 = false -> in_user (fst r1) = false) /\ (ins g1 -> ins (fst r1)))
     (gz_zero ops1 gfuel g1) (gz_zero ops2 gfuel g2).
Proof.
  intros g1 g2 H Hm. unfold gz_zero.
  rwalk rcW1 nrm_W.
  all: repeat match goal with Hc : _ <> _ -> _ |- _ => specialize (Hc ltac:(simpl; lia)) end; rhyp.
  7: try (eapply (rh_mono _ _ _ _ _ RH);
            [ eapply (R_gz_zero_loop _ _ _ _ 0); [rsideW | rsideW | rsideW | intros Hf; discriminate]
            | intros ? ? ?; rhyp; try rfinW_e ]).
  6: try (eapply (rh_mono _ _ _ _ _ RH);
            [ eapply (R_gz_zero_loop _ _ _ _ 0); [rsideW | rsideW | rsideW | intros Hf; discriminate]
            | intros ? ? ?; rhyp; try rfinW_e ]).
  5: try (eapply (rh_mono _ _ _ _ _ RH);
            [ eapply (R_gz_zero_loop _ _ _ _ 0); [rsideW | rsideW | rsideW | intros Hf; discriminate]
            | intros ? ? ?; rhyp; try rfinW_e ]).
  4: try (eapply (rh_mono _ _ _ _ _ RH);
            [ eapply (R_gz_zero_loop _ _ _ _ 0); [rsideW | rsideW | rsideW | intros Hf; discriminate]
            | intros ? ? ?; rhyp; try rfinW_e ]).
  3: try (eapply (rh_mono _ _ _ _ _ RH);
            [ eapply (R_gz_zero_loop _ _ _ _ 0); [rsideW | rsideW | rsideW | intros Hf; discriminate]
            | intros ? ? ?; rhyp; try rfinW_e ]).
  2: try (eapply (rh_mono _ _ _ _ _ RH);
            [ eapply (R_gz_zero_loop _ _ _ _ 0); [rsideW | rsideW | rsideW | intros Hf; discriminate]
            | intros ? ? ?; rhyp; try rfinW_e ]).
  1: try (eapply (rh_mono _ _ _ _ _ RH);
            [ eapply (R_gz_zero_loop _ _ _ _ 0); [rsideW | rsideW | rsideW | intros Hf; discriminate]
            | intros ? ? ?; rhyp; try rfinW_e ]).
  3: try rfinW_e; rdone.
  2: try rfinW_e; rdone.
  1: try rfinW_e; rdone.
Qed.

(** A pending seek: its zeros.  zlib 1.4: the test is on the pending skip itself (the ghost [g_seek] follows it). *)
Lemma R_gz_seek_pending : forall (g1 : G1) (g2 : G2), RG g1 g2 -> g_mode g1 <> GZ_READ ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ g_mode (fst r1) = g_mode g1 /\ (snd r1 <> -1 -> UOK g1 -> UOK (fst r1))
                   /\ (snd r1 = -1 -> g_err (fst r1) <> Z_OK) /\ (g_size g1 <> 0 -> g_size (fst r1) = g_size g1)
                   /\ (snd r1 <> -1 -> ZOK g1 -> ZOK (fst r1))
                   /\ (g_skip g1 = 0 -> ain0 g1 -> ain0 (fst r1))
                   /\ (in_user g1 = false -> in_user (fst r1) = false) /\ (ins g1 -> ins (fst r1)))
     (gz_seek_pending ops1 gfuel g1) (gz_seek_pending ops2 gfuel g2).
Proof.
  intros g1 g2 H Hm. unfold gz_seek_pending.
  rwalk ltac:(first [rcW1 | eapply R_gz_zero; rsideW]) nrm_W.
  all: try rfinW_e; rdone.
Qed.

(** [UOK] of a state the walker reached, from the facts in the context. *)
Local Ltac ruok :=
  let Hu := fresh "Hu" in intro Hu; rtests; first [ rhyp; rmp; first [assumption | rarith | congruence] | rspec_with rprem_c; rhyp; rmp; first [assumption | rarith | congruence] | rspec_with rprem_s; rhyp; rmp; first [assumption | rarith | congruence] | rspec_with rprem2_r; rhyp; rmp; first [assumption | rarith | congruence] | rspec_with rprem2; rhyp; rmp;
  first [assumption | rarith | congruence] ].
(** A call rule's side goal, also from the implications in the context. *)
Local Ltac rsideW2 :=
  first [ rsideW | rtests; first [ rhyp; rmp; first [assumption | rarith | req] | rspec_with rprem_c; rhyp; rmp; first [assumption | rarith | req] | rspec_with rprem_s; rhyp; rmp; first [assumption | rarith | req] | rspec_with rprem2_r; rhyp; rmp; first [assumption | rarith | req] | rspec_with rprem2; rhyp; rmp; first [assumption | rarith | req] ] ].

(** zlib 1.4: the loops answer [option Z]; the walker's facts on [None] / [Some _] answers, by cases. *)
Local Ltac ropt :=
  repeat match goal with
  | Hc : Some _ <> None -> _ |- _ => specialize (Hc ltac:(discriminate))
  | Hc : None = None -> _ |- _ => specialize (Hc eq_refl)
  | Hc : @None ?A <> None -> _ |- _ => clear Hc
  | Hc : Some _ = None -> _ |- _ => clear Hc
  end.

(** Small writes: the caller's bytes appended to the pending input in [in], compressed whenever it fills. *)
Lemma R_gz_wbuf_loop : forall n (g1 : G1) (g2 : G2) buf len, RG g1 g2 -> g_mode g1 <> GZ_READ ->
  0 < g_size g1 -> 0 <= len <= zlen buf -> UOK g1 -> ins g1 ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ g_mode (fst r1) = g_mode g1
                   /\ in_user (fst r1) = false /\ ins (fst r1) /\ (snd r1 <> None -> g_err (fst r1) <> Z_OK))
     (gz_wbuf_loop ops1 gfuel n g1 buf len) (gz_wbuf_loop ops2 gfuel n g2 buf len).
Proof.
  induction n as [|n IH]; intros g1 g2 buf len H Hm Hs Hl HU HI; cbn [gz_wbuf_loop].
  - runr.
  - pose proof (rg_wf _ _ _ _ H) as W.
    destruct (in_user g1) eqn:Eu.
    + (* next_in in a caller's buffer: no input is pending, so it moves to [in] *)
      assert (Ea : s_ain (g_strm g1) = 0) by (apply HU; reflexivity).
      cbv zeta. rsync. rewrite Ea. cbn [Z.eqb].
      rwalk rcW1 nrm_W.
      all: repeat match goal with Hc : g_size _ <> 0 -> _ |- _ => specialize (Hc ltac:(simpl; lia)) end; rhyp.
      3: try (eapply (rh_mono _ _ _ _ _ RH);
                [ eapply IH; [rsideW | rsideW | rsideW | rsideW | ruok | first [rins_fast | rins_s | rins]]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      2: try (eapply (rh_mono _ _ _ _ _ RH);
                [ eapply IH; [rsideW | rsideW | rsideW | rsideW | ruok | first [rins_fast | rins_s | rins]]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      1: try (eapply (rh_mono _ _ _ _ _ RH);
                [ eapply IH; [rsideW | rsideW | rsideW | rsideW | ruok | first [rins_fast | rins_s | rins]]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      2: try rfinW_e; rdone.
      1: try rfinW_e; rdone.
    + (* zlib 1.4 (B1): the bound by size is the row's [ins], not WF's *)
      pose proof (in_off_soff _ Eu) as Eos. pose proof (proj1 (in_room _ W Eu)) as Hr0.
      assert (Hr : 0 <= in_off g1 /\ in_off g1 + s_ain (g_strm g1) <= g_size g1)
        by (split; [exact Hr0 | rewrite Eos; exact HI]).
      cbv zeta. rsync. destruct (s_ain (g_strm g1) =? 0) eqn:Ea0; cbv iota.
      2: rwalk rcW1 nrm_W.
      1: rwalk rcW1 nrm_W.
      all: repeat match goal with Hc : g_size _ <> 0 -> _ |- _ => specialize (Hc ltac:(simpl; lia)) end; rhyp.
      6: try (eapply (rh_mono _ _ _ _ _ RH);
                [ eapply IH; [rsideW | rsideW | rsideW | rsideW | ruok | first [rins_fast | rins_s | rins]]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      5: try (eapply (rh_mono _ _ _ _ _ RH);
                [ eapply IH; [rsideW | rsideW | rsideW | rsideW | ruok | first [rins_fast | rins_s | rins]]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      4: try (eapply (rh_mono _ _ _ _ _ RH);
                [ eapply IH; [rsideW | rsideW | rsideW | rsideW | ruok | first [rins_fast | rins_s | rins]]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      3: try (eapply (rh_mono _ _ _ _ _ RH);
                [ eapply IH; [rsideW | rsideW | rsideW | rsideW | ruok | first [rins_fast | rins_s | rins]]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      2: try (eapply (rh_mono _ _ _ _ _ RH);
                [ eapply IH; [rsideW | rsideW | rsideW | rsideW | ruok | first [rins_fast | rins_s | rins]]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      1: try (eapply (rh_mono _ _ _ _ _ RH);
                [ eapply IH; [rsideW | rsideW | rsideW | rsideW | ruok | first [rins_fast | rins_s | rins]]
                | intros ? ? ?; rhyp; try rfinW_e ]).
      4: try rfinW_e; rdone.
      3: try rfinW_e; rdone.
      2: try rfinW_e; rdone.
      1: try rfinW_e; rdone.
Qed.

(** After a large write's round: where next_in is and in which list (deflate's advance keeps [ssig]). *)
Local Ltac wdir_sig :=
  repeat match goal with
  | HS : ssig ?a = ssig _ |- _ =>
      let E1 := fresh "E1" in let E2 := fresh "E2" in
      autorewrite with gzv in HS; unfold ssig in HS; injection HS as E1 E2; simpl in E1
  end.
(** A premise of the next round, on the state [set_pos _ a]. *)
Local Ltac wdir_side :=
  first [ rsideW
        | autorewrite with gzv in *; gsimp;
          repeat match goal with |- context [ubuf (set_pos ?p ?x)] => change (ubuf (set_pos p x)) with (ubuf x) end;
          repeat match goal with E : ubuf ?x = _ |- context [ubuf ?x] => rewrite E end;
          first [assumption | congruence | rarith] ].

(** Large writes: compress straight from the caller's buffer, at most UINT_MAX bytes a round.  zlib 1.4: a round
    that did not fail used all of its chunk; a failed one points next_in back at [in] with nothing pending. *)
Lemma R_gz_wdir_loop : forall n (g1 : G1) (g2 : G2) len, RG g1 g2 -> g_mode g1 <> GZ_READ ->
  0 < g_size g1 -> in_user g1 = true -> 0 <= len < 2 ^ 31 -> soff g1 + len <= zlen (ubuf g1) ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ g_mode (fst r1) = g_mode g1
                   /\ (snd r1 = None -> s_ain (g_strm (fst r1)) = 0) /\ (snd r1 <> None -> g_err (fst r1) <> Z_OK)
                   /\ (snd r1 <> None -> in_user (fst r1) = false) /\ (snd r1 <> None -> ins (fst r1)))
     (gz_wdir_loop ops1 gfuel n g1 len) (gz_wdir_loop ops2 gfuel n g2 len).
Proof.
  induction n as [|n IH]; intros g1 g2 len H Hm Hs Hu1 Hl Hb; cbn [gz_wdir_loop].
  - runr.
  - pose proof (soff_nonneg _ (rg_wf _ _ _ _ H)) as Ho.
    rwalk rcW1 nrm_W.
    all: repeat match goal with Hc : g_size _ <> 0 -> _ |- _ => specialize (Hc ltac:(simpl; lia)) end; rhyp.
    3: rtests; rspec; rmp; rain0; wdir_sig.
    2: rtests; rspec; rmp; rain0; wdir_sig.
    1: rtests; rspec; rmp; rain0; wdir_sig.
    3: try (eapply (rh_mono _ _ _ _ _ RH);
              [ eapply IH; [wdir_side | wdir_side | wdir_side | wdir_side | wdir_side | wdir_side]
              | intros ? ? ?; rhyp; ropt; try rfinW_e ]).
    2: try (eapply (rh_mono _ _ _ _ _ RH);
              [ eapply IH; [wdir_side | wdir_side | wdir_side | wdir_side | wdir_side | wdir_side]
              | intros ? ? ?; rhyp; ropt; try rfinW_e ]).
    1: try (eapply (rh_mono _ _ _ _ _ RH);
              [ eapply IH; [wdir_side | wdir_side | wdir_side | wdir_side | wdir_side | wdir_side]
              | intros ? ? ?; rhyp; ropt; try rfinW_e ]).
    2: try rfinW_e; rdone.
    1: try rfinW_e; rdone.
Qed.

(** What gz_write gives (zlib 1.4): next_in points into [in] on every exit. *)
Local Notation Rwrite g1 := (fun (r1 : G1 * Z) (r2 : G2 * Z) =>
  Rgz RG r1 r2 /\ g_mode (fst r1) = g_mode g1 /\ in_user (fst r1) = false /\ ins (fst r1)).

(** After the pending seek: small writes into [in], or large ones from the caller's buffer. *)
Lemma R_gzw_tail : forall (g1 : G1) (g2 : G2) buf len, RG g1 g2 -> g_mode g1 <> GZ_READ -> 0 < g_size g1 ->
  in_user g1 = false -> ins g1 -> 0 <= len <= zlen buf -> len < 2 ^ 31 ->
  RM (Rwrite g1) (gzw_tail ops1 gfuel g1 buf len) (gzw_tail ops2 gfuel g2 buf len).
Proof.
  intros g1 g2 buf len H Hm Hs Hnu HI Hl Hl31. unfold gzw_tail.
  rwalk ltac:(first [ rcW1
                    | eapply R_gz_wbuf_loop; [rsideW2 | rsideW2 | rsideW2 | rsideW2 | ruok | first [rsideW2 | rins_fast | rins_s | rins]]
                    | eapply R_gz_wdir_loop; rsideW2 ]) nrm_W.
  (* zlib 1.4: the loops' [option Z] answers, by cases; then their facts *)
  all: repeat match goal with |- context [match ?fl with None => _ | Some _ => _ end] => is_var fl; destruct fl end.
  11: rhyp; ropt; rtests; rspec; rmp.
  10: rhyp; ropt; rtests; rspec; rmp.
  9: rhyp; ropt; rtests; rspec; rmp.
  8: rhyp; ropt; rtests; rspec; rmp.
  7: rhyp; ropt; rtests; rspec; rmp.
  6: rhyp; ropt; rtests; rspec; rmp.
  5: rhyp; ropt; rtests; rspec; rmp.
  4: rhyp; ropt; rtests; rspec; rmp.
  3: rhyp; ropt; rtests; rspec; rmp.
  2: rhyp; ropt; rtests; rspec; rmp.
  1: rhyp; ropt; rtests; rspec; rmp.
  11: try rfinW_e; rdone.
  10: try rfinW_e; rdone.
  9: try rfinW_e; rdone.
  8: try rfinW_e; rdone.
  7: try rfinW_e; rdone.
  6: try rfinW_e; rdone.
  5: try rfinW_e; rdone.
  4: try rfinW_e; rdone.
  3: try rfinW_e; rdone.
  2: try rfinW_e; rdone.
  1: try rfinW_e; rdone.
Qed.

(** gz_write: allocate, the pending seek, then its tail. *)
Lemma R_gz_write : forall (g1 : G1) (g2 : G2) buf len, RG g1 g2 -> g_mode g1 <> GZ_READ -> in_user g1 = false ->
  ins g1 -> 0 <= len <= zlen buf -> len < 2 ^ 31 ->
  RM (Rwrite g1) (gz_write ops1 gfuel g1 buf len) (gz_write ops2 gfuel g2 buf len).
Proof.
  intros g1 g2 buf len H Hm Hnu HI Hl Hl31. rewrite (gz_write_tail ops1), (gz_write_tail ops2).
  rwalk ltac:(first [ rcW1 | eapply R_gz_seek_pending; rsideW
                    | eapply R_gzw_tail; [rsideW | rsideW2 | rsideW2 | first [rsideW2 | rnu_fast | rnu_c | rnu] | first [rsideW2 | rins_fast | rins_s | rins]
                                         | rsideW | rsideW] ]) nrm_W.
  6: try rfinW_e; rdone.
  5: try rfinW_e; rdone.
  4: try rfinW_e; rdone.
  3: try rfinW_e; rdone.
  2: try rfinW_e; rdone.
  1: try rfinW_e; rdone.
Qed.

(** The API's first test, on related handles. *)
Lemma not_writing_rg : forall (g1 : G1) (g2 : G2), RG g1 g2 -> not_writing g2 = not_writing g1.
Proof.
  intros g1 g2 H. unfold not_writing.
  rewrite <- (rc_mode _ _ (rg_c _ _ _ _ H)), <- (rc_err _ _ (rg_c _ _ _ _ H)), <- (rc_again _ _ (rg_c _ _ _ _ H)).
  reflexivity.
Qed.

Lemma not_writing_false : forall (g : G1), not_writing g = false ->
  g_mode g = GZ_WRITE /\ (g_err g = Z_OK \/ g_again g <> 0).
Proof.
  intros g E. unfold not_writing in E. apply orb_false_iff in E as [E1 E2].
  apply negb_false_iff, Z.eqb_eq in E1. split; [exact E1|].
  apply andb_false_iff in E2 as [E2|E2].
  - left. apply negb_false_iff, Z.eqb_eq in E2. exact E2.
  - right. apply Z.eqb_neq in E2. exact E2.
Qed.

End Write.
