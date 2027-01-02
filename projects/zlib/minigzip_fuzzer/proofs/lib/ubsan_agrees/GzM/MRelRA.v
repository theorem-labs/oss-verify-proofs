(** * GzM.MRelRA — the related runs of Gz/GzRead's API (learnings-courier, 2026-10-21; E0's SOUND, read side)

    gzread, gzfread, gzgetc / gzgetc_, gzungetc, gzgets, gzdirect, gzclose_r, over GzM/MRelR's internals.  Between
    calls a handle meets [RKo]: a read handle meets GzM/MRelR's [RK] on the plain side. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel MRelU MRelO MRelW MRelR.
Import ListNotations.
Local Open Scope Z_scope.

(** The invariant between calls: [RK] on a read handle. *)
Definition RKm {ptr DS IS} (g : gzst ptr DS IS) : Prop := g_mode g = GZ_READ -> RK g.
Definition RKo {ptr DS IS} (f : option (gzst ptr DS IS)) : Prop :=
  match f with Some g => RKm g | None => True end.

(** A read call's frame: the mode is kept, and a handle that is not a read handle comes back unchanged (the read
    check returns it at once); no handle comes from a NULL one. *)
Definition HR {ptr DS IS} (f f' : option (gzst ptr DS IS)) : Prop :=
  match f, f' with
  | Some g, Some g' => g_mode g' = g_mode g /\ (g_mode g <> GZ_READ -> g' = g)
  | None, Some _ => False
  | _, None => True
  end.

(** gzungetc's read handle when no gz_look ran (it was not fresh): allocated.  (zlib 1.4: gzungetc tests the mode
    first, so the set-up's test has two parts.) *)
Lemma ungetc_pos : forall {ptr DS IS} (g : gzst ptr DS IS), RK g -> WF g ->
  ((g_how g =? LOOK) && (x_have (g_x g) =? 0)) = false -> 0 < g_size g.
Proof.
  intros ptr DS IS g (_ & _ & _ & _ & _ & KH & _) W E.
  pose proof (wf_have _ W) as Hh.
  destruct (g_how g =? LOOK) eqn:Eh; try rewrite Eh in E; cbn [andb] in E.
  - apply Z.eqb_neq in E. lia.
  - apply Z.eqb_neq in Eh. apply KH. exact Eh.
Qed.

(** zlib 1.4: gzungetc goes on unless [err bad && again = 0 && size = 0].  A read handle is not stalled ([RK]),
    and one with no serious error has its buffers (gz_look's result, or [ungetc_pos]); so past that test the
    handle is allocated. *)
Lemma unget_pos14 : forall {ptr DS IS} (g : gzst ptr DS IS), WF g -> g_again g = 0 ->
  ((g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> 0 < g_size g) ->
  (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) && (g_again g =? 0) && (g_size g =? 0)) = false ->
  0 < g_size g.
Proof.
  intros ptr DS IS g W Ha Hp E. pose proof (wf_size _ W) as Hs.
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:Ee.
  - try rewrite Ee in E. rewrite Ha in E. cbn in E. apply Z.eqb_neq in E. lia.
  - apply Hp. apply negb_false_iff, orb_true_iff in Ee.
    destruct Ee as [Ee|Ee]; apply Z.eqb_eq in Ee; [left|right]; exact Ee.
Qed.

Lemma find_combine_seq : forall (f : nat * Z -> bool) (l : list Z) s i x,
  find f (combine (seq s (length l)) l) = Some (i, x) -> (s <= i < s + length l)%nat.
Proof.
  induction l as [|a l IH]; intros s i x E; cbn in E |- *; [discriminate|].
  destruct (f (s, a)) eqn:Ef; [inversion E; subst; lia | apply IH in E; lia].
Qed.

(* ------------------------------------------------------------------------- *)
(* Buffer rules of the API                                                   *)
(* ------------------------------------------------------------------------- *)

Section BufsA.
Context {p1 p2 DS1 DS2 IS1 IS2 : Type}.
Variable RD : DS1 -> DS2 -> Prop.
Variable RI : IS1 -> IS2 -> Prop.
Local Notation G1 := (gzst p1 DS1 IS1).
Local Notation G2 := (gzst p2 DS2 IS2).
Local Notation RG := (RG RD RI).

(** gzgetc's byte at x.next is the same on both sides. *)
Lemma out_win_lget : forall (g1 : G1) (g2 : G2), RG g1 g2 -> g_mode g1 = GZ_READ -> 0 < x_have (g_x g1) ->
  lget (b_data (g_out g1)) (x_next (g_x g1)) = lget (b_data (g_out g2)) (x_next (g_x g1)).
Proof.
  intros g1 g2 [C Hz Hi Ho W] Hm Hh. pose proof (wf_xnext _ W) as Hx. apply (agrees_lget _ _ _ _ Ho).
  right. split; [exact Hm | lia].
Qed.

(** gzgetc's fast path: one byte taken from the window (x.next and x.pos up by one, x.have down by one). *)
Lemma RG_getc : forall (g1 : G1) (g2 : G2), RG g1 g2 -> g_mode g1 = GZ_READ -> 0 < x_have (g_x g1) ->
  RG (set_xnext (x_next (g_x g1) + 1) (set_pos (x_pos (g_x g1) + 1) (set_have (x_have (g_x g1) - 1) g1)))
     (set_xnext (x_next (g_x g1) + 1) (set_pos (x_pos (g_x g1) + 1) (set_have (x_have (g_x g1) - 1) g2))).
Proof.
  intros g1 g2 [C Hz Hi Ho W] Hm Hh. pose proof (wf_xnext _ W) as Hx. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - eapply agrees_mono; [exact Ho|].
    intros i [Hr|(Hm' & Hr)]; gsimp_in Hr; [left; exact Hr | right; split; [exact Hm | lia]].
  - destruct W; constructor; gsimp; try assumption; try lia.
    all: intros Hn'; contradiction.
Qed.

(** gzgets' copy: [z] bytes taken from the window (x.pos and x.next up by [z], x.have down by [z]). *)
Lemma RG_take : forall (g1 : G1) (g2 : G2) z, RG g1 g2 -> g_mode g1 = GZ_READ -> 0 <= z <= x_have (g_x g1) ->
  RG (set_pos (x_pos (g_x g1) + z) (set_xnext (x_next (g_x g1) + z) (set_have (x_have (g_x g1) - z) g1)))
     (set_pos (x_pos (g_x g1) + z) (set_xnext (x_next (g_x g1) + z) (set_have (x_have (g_x g1) - z) g2))).
Proof.
  intros g1 g2 z [C Hz Hi Ho W] Hm Hh. pose proof (wf_xnext _ W) as Hx. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - eapply agrees_mono; [exact Ho|].
    intros i [Hr|(Hm' & Hr)]; gsimp_in Hr; [left; exact Hr | right; split; [exact Hm | lia]].
  - destruct W; constructor; gsimp; try assumption; try lia.
    all: intros Hn'; contradiction.
Qed.

(** gzungetc into an empty buffer: the byte at the end of [out], x.next there, x.have = 1. *)
Lemma RG_unget1 : forall (g1 : G1) (g2 : G2) b1 b2 c1 c2, RG g1 g2 -> b1 = b2 -> c1 = c2 -> c1 = 2 * g_size g1 - 1 ->
  0 < g_size g1 -> g_mode g1 = GZ_READ -> x_have (g_x g1) = 0 ->
  RG (set_outb (lset1 (b_data (g_out g1)) c1 b1) (set_xnext c1 (set_have 1 g1)))
     (set_outb (lset1 (b_data (g_out g2)) c2 b2) (set_xnext c2 (set_have 1 g2))).
Proof.
  intros g1 g2 b b2 c c2 [C Hz Hi Ho W] <- <- Ec Hs Hm Hh. unfold lset1. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - gsimp. eapply agrees_mono; [apply agrees_lput; exact Ho|].
    intros i [Hr|(Hm' & Hr)]; gsimp_in Hr; [left; left; exact Hr | right; cbn [length]; lia].
  - destruct W; constructor; gsimp; try assumption; try lia.
    all: intros Hn; contradiction.
Qed.

(** gzungetc's slide: the buffered bytes at the start of [out] copied to its end. *)
Lemma RG_slide : forall (g1 : G1) (g2 : G2) d1 d2 h1 h2, RG g1 g2 -> RK g1 -> g_mode g1 = GZ_READ ->
  x_next (g_x g1) = 0 -> h1 = x_have (g_x g1) -> h2 = h1 -> d1 = 2 * g_size g1 - h1 -> d2 = d1 -> 0 < g_size g1 ->
  RG (set_xnext d1 (set_outb (lput (b_data (g_out g1)) d1 (lsub (b_data (g_out g1)) 0 h1)) g1))
     (set_xnext d2 (set_outb (lput (b_data (g_out g2)) d2 (lsub (b_data (g_out g2)) 0 h2)) g2)).
Proof.
  intros g1 g2 d d2 h h2 H (_ & KO & _ & _ & _ & _) Hm Hx -> -> -> -> Hs.
  pose proof (out_win_lsub RD RI g1 g2 (x_have (g_x g1)) H Hm) as Ew. rewrite Hx in Ew.
  pose proof (wf_have _ (rg_wf _ _ _ _ H)) as Hh. specialize (KO Hs).
  assert (Hl : length (lsub (b_data (g_out g1)) 0 (x_have (g_x g1))) = Z.to_nat (x_have (g_x g1))).
  { rewrite length_lsub. lia. }
  rewrite <- (Ew ltac:(lia)).
  destruct H as [C Hz Hi Ho W]. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - gsimp. eapply agrees_mono; [apply agrees_lput; exact Ho|].
    intros i [Hr|(Hm' & Hr)]; gsimp_in Hr; [left; left; exact Hr | right; rewrite Hl; lia].
  - destruct W; constructor; gsimp; try assumption; try lia.
Qed.

(** gzungetc's push-back: one more byte just before the buffered ones. *)
Lemma RG_unget2 : forall (g1 : G1) (g2 : G2) n1 n2 b1 b2 h1 h2, RG g1 g2 -> n1 = n2 -> b1 = b2 -> h1 = h2 ->
  n1 = x_next (g_x g1) - 1 -> h1 = x_have (g_x g1) + 1 -> 1 <= x_next (g_x g1) ->
  x_have (g_x g1) + 1 <= 2 * g_size g1 -> g_mode g1 = GZ_READ ->
  RG (set_outb (lset1 (b_data (g_out g1)) n1 b1) (set_xnext n1 (set_have h1 g1)))
     (set_outb (lset1 (b_data (g_out g2)) n2 b2) (set_xnext n2 (set_have h2 g2))).
Proof.
  intros g1 g2 n n2 b b2 h h2 [C Hz Hi Ho W] <- <- <- -> -> Hx Hh Hm. unfold lset1.
  pose proof (wf_have _ W) as Hh0. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - gsimp. eapply agrees_mono; [apply agrees_lput; exact Ho|].
    intros i [Hr|(Hm' & Hr)]; gsimp_in Hr; [left; left; exact Hr|].
    destruct (Nat.eq_dec i (Z.to_nat (x_next (g_x g1) - 1))) as [Ei|Ni].
    + right. cbn [length]. lia.
    + left. right. split; [exact Hm | lia].
  - destruct W; constructor; gsimp; try assumption; try lia.
    all: intros Hn; contradiction.
Qed.

End BufsA.

(* ------------------------------------------------------------------------- *)
(* Tactics                                                                   *)
(* ------------------------------------------------------------------------- *)

Ltac rg_A :=
  match goal with
  | |- MRel.RG _ _ (set_xnext _ (set_pos _ (set_have _ _))) _ => eapply RG_getc
  | |- MRel.RG _ _ (set_pos _ (set_xnext _ (set_have _ _))) _ => eapply RG_take
  | |- MRel.RG _ _ (set_outb (lset1 _ _ _) (set_xnext _ (set_have 1 _))) _ =>
      first [ eapply RG_unget1 | eapply RG_unget2 ]
  | |- MRel.RG _ _ (set_outb (lset1 _ _ _) (set_xnext _ (set_have _ _))) _ => eapply RG_unget2
  | |- MRel.RG _ _ (set_xnext _ (set_outb (lput _ _ (lsub _ 0 _)) _)) _ => eapply RG_slide
  end.
(** gzgets' newline search: the count it copies is within the window it searched. *)
Ltac rfindA :=
  match goal with H : match find ?f (combine (seq 0 (length ?l)) ?l) with _ => _ end = (?z, ?b) |- _ =>
    let i := fresh "i" in let x := fresh "x" in let Ef := fresh "Ef" in
    destruct (find f (combine (seq 0 (length l)) l)) as [[i x]|] eqn:Ef; injection H as <- <-;
    [ pose proof (find_combine_seq _ _ _ _ _ Ef) | ]; rewrite ?length_lsub in *
  end.

(** The [&&] tests split into their parts, and [negb] tests turned around. *)
Ltac rand := repeat match goal with
                    | H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H
                    | H : negb _ = true |- _ => apply negb_true_iff in H
                    | H : negb _ = false |- _ => apply negb_false_iff in H
                    end.

(** The mode of a handle that passed a read check (itself, or one whose mode the calls since then kept). *)
Ltac rmodeA := first [ assumption | congruence | (apply not_reading_false; assumption) | (rand; rtests; congruence)
                     | (match goal with N : not_reading ?g = false |- _ =>
                          pose proof (not_reading_false g N); gsimp; congruence end) ].

(** [RK] of a state, also from [RKm] and a passed mode test (of that state, or of the state a frame came from). *)
Ltac rkA :=
  try unfold lset1 in *;
  first [ rkR
        | (match goal with K : RKm ?g, N : not_reading ?g = false |- RK _ =>
             let K' := fresh "K" in pose proof (K (not_reading_false g N)) as K'; rkR end)
        | (match goal with K : RKm ?g, Hm : g_mode ?h = GZ_READ |- RK ?h =>
             let K' := fresh "K" in
             assert (K' : RK g) by (apply K; gsimp_in Hm; unfold efr, strm_eq in *;
                                    repeat match goal with H : _ /\ _ |- _ => destruct H end;
                                    first [exact Hm | congruence]);
             rkR end)
        | unfold RKm in *;
          match goal with K : g_mode ?g = GZ_READ -> RK ?g |- RK ?g =>
            apply K; first [ assumption | (apply not_reading_false; assumption) | (rtests; rarithR)
                           | (rand; rtests; rarithR) ] end ].

(** zlib 1.4: a read handle is not stalled, from its [RK]. *)
Ltac rag0A :=
  match goal with |- g_again ?g = 0 =>
    let K' := fresh "K" in
    assert (K' : RK g) by rkA; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 K'))))))
  end.

(** [0 < size] of a read handle: an inflate state, size kept by a call, or (zlib 1.4) gzungetc's state past its
    "error and no buffers" test: gz_look's result with no serious error, or a handle that needed no look. *)
Ltac rposA :=
  match goal with |- 0 < g_size _ =>
    gsimp;
    first [ rsize | rarithR
          | match goal with H : 0 < g_size ?x -> 0 < g_size ?g |- 0 < g_size ?g => apply H; rposA end
          | match goal with E : g_size ?a = g_size ?x |- 0 < g_size ?a => rewrite E; rposA end
          | (eapply unget_pos14;
               [ eapply rg_wf; eassumption | rag0A
               | first [ assumption
                       | (intros _; eapply ungetc_pos; [rkA | eapply rg_wf; eassumption | assumption]) ]
               | assumption ])
          | (eapply ungetc_pos; [rkA | eapply rg_wf; eassumption | assumption])
          | (rspec_with ltac:(first [assumption | rarithR]); rmp; first [assumption | rarithR]) ]
  end.

Ltac rgA := try rsync; repeat (first [rg_A | rg_R | rg_step | rg_W]);
  first [eassumption | req | rarithR | rzlib | (rtests; rarithR) | rsize | rposA | rkA
        | (apply not_reading_false; assumption) | (lazymatch goal with |- g_mode _ = GZ_READ => rmodeA end)
        | (intros ?; discriminate)].

(** [RKo] of a result. *)
Ltac rkoA := cbn [RKo fst snd]; first [ exact I | (unfold RKm; intros ?; rkA) ].

Ltac rsideA :=
  first [ rgA
        | let H := rh_of in rewrite ?(rh_strerror _ _ _ _ _ H), ?(rh_vsnprintf _ _ _ _ _ H); reflexivity
        | rarithR | (rand; rtests; rarithR) | assumption | rkA | (apply not_reading_false; assumption)
        | (intros ?E; first [discriminate | rarithR | (gsimp; rtests; rarithR) | assumption]) ].

(** The bytes a call returns: the same on both sides. *)
Ltac rbytesA :=
  try rsync;
  first [ reflexivity
        | (eapply win_app; [eassumption | rmodeA | rarithR])
        | (eapply out_win_lget; [eassumption | rmodeA | rarithR]) ].

(** [HR] of a result: the same handle, or one whose mode the calls kept (a read handle, so the second part is void);
    also its two parts, once the walker has unfolded it. *)
Ltac rmodeEqA :=
  gsimp; first [ reflexivity | assumption | congruence
               | (unfold efr, strm_eq in *; repeat match goal with H : _ /\ _ |- _ => destruct H end;
                  gsimp; congruence) ].
Ltac rnotRdA := let Hn := fresh "Hn" in intros Hn; first [ reflexivity | (exfalso; apply Hn; rmodeA) ].
Ltac rhrA :=
  lazymatch goal with
  | |- HR _ _ => cbn [HR fst snd]; first [ exact I | (split; [rmodeEqA | rnotRdA]) ]
  | |- g_mode _ = g_mode _ => rmodeEqA
  | |- g_mode _ <> GZ_READ -> _ = _ => rnotRdA
  end.

(** MRelR's finisher with the API's own buffer rules ([rg_A], in [rgA]). *)
Ltac rfinRA := rtests; rmp;
  try (match goal with |- context [efr _ _] => unfold efr, strm_eq end);
  rfin_with ltac:(idtac; rgA).

Ltac rfinA := rtests; rmp; cbv beta; try unfold Ro; try unfold Rprod; cbn [fst snd Ropt];
  repeat match goal with |- _ /\ _ => split end;
  first [ exact I | rhrA | rkoA | rnrR | rbytesA | rfinRA | rgA | rfinL ].

Ltac nrm_R E := unfold not_reading, read_blocked in E.

(* ------------------------------------------------------------------------- *)
(* The API                                                                   *)
(* ------------------------------------------------------------------------- *)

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
Local Notation RGo := (RGo RD RI).

(** zlib 1.4: past the read check a stall is cleared (gz_error(Z_OK, NULL) when [again] is set); gz_error's frame
    either way. *)
Lemma R_read_unstall : forall (g1 : G1) (g2 : G2), RG g1 g2 ->
  RM (fun h1 h2 => RG h1 h2 /\ efr g1 h1 /\ efr g2 h2 /\ g_how h1 = g_how g1 /\ g_again h1 = g_again g1)
     (read_unstall ops1 g1) (read_unstall ops2 g2).
Proof.
  intros g1 g2 H. unfold read_unstall. rewrite <- (rc_again _ _ (rg_c _ _ _ _ H)).
  destruct (negb (g_again g1 =? 0)).
  - eapply (rh_mono _ _ _ _ _ RH); [apply (R_gz_error_kf RH); [exact H | reflexivity | reflexivity]|].
    intros a b (Hab & F1 & F2 & Fw & _ & Fg). exact (conj Hab (conj F1 (conj F2 (conj Fw Fg)))).
  - rret. split; [exact H|]. unfold efr, strm_eq. intuition.
Qed.

Local Ltac rcA :=
  first [ match goal with |- _ (gz_error _ _ ?e _) _ =>
            let Hn := fresh "Hn" in assert (Hn : e <> Z_OK) by rerr_ne;
            eapply (R_gz_error_kne RH); [rsideA | rsideA | rsideA | exact Hn]
          end
        | eapply (R_gz_error_kf RH); rsideA
        | rcR0
        | eapply R_read_unstall; rsideA
        | eapply (R_gz_read RH gfuel); [rsideA | rkA | rsideA | rsideA]
        | eapply (R_gz_look RH gfuel); [rsideA | rkA | rsideA]
        | eapply (R_gz_fetch RH gfuel); [rsideA | rkA | rsideA]
        | eapply (R_gz_skip_pending RH gfuel); [rsideA | rkA | rsideA] ].

(** Debugging: what is left of a result after rfinA's split, part by part. *)
Ltac rfinA_parts := rtests; rmp; cbv beta; try unfold Ro; try unfold Rprod; cbn [fst snd Ropt];
  repeat match goal with |- _ /\ _ => split end;
  try (first [ exact I | rhrA | rkoA | rnrR | rbytesA | rfinRA | rgA | rfinL ]).

Local Ltac rapi := cbv beta; rwalk rcA nrm_R; try rfinA; rfinA_parts; rdbg.

Lemma R_gzread : forall (f1 : option G1) (f2 : option G2) len, RGo f1 f2 -> RKo f1 -> 0 <= len ->
  RM (fun r1 r2 => Rprod (Ro RG) eq r1 r2 /\ RKo (fst (fst r1)) /\ HR f1 (fst (fst r1))) (gzread ops1 gfuel f1 len) (gzread ops2 gfuel f2 len).
Proof.
  intros f1 f2 len H K Hl. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, K; unfold gzread; rapi.
Qed.

Lemma R_gzfread : forall (f1 : option G1) (f2 : option G2) size nitems, RGo f1 f2 -> RKo f1 ->
  RM (fun r1 r2 => Rprod (Ro RG) eq r1 r2 /\ RKo (fst (fst r1)) /\ HR f1 (fst (fst r1)))
     (gzfread ops1 gfuel size nitems f1) (gzfread ops2 gfuel size nitems f2).
Proof.
  intros f1 f2 size nitems H K. pose proof (Z.mod_pos_bound (nitems * size) (2 ^ 64) eq_refl) as Hm.
  destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, K; unfold gzfread; rapi.
Qed.

Lemma R_gzgetc : forall (f1 : option G1) (f2 : option G2), RGo f1 f2 -> RKo f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1) /\ HR f1 (fst r1)) (gzgetc ops1 gfuel f1) (gzgetc ops2 gfuel f2).
Proof.
  intros f1 f2 H K. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, K; unfold gzgetc; rapi.
Qed.


Lemma R_gzungetc : forall (f1 : option G1) (f2 : option G2) c, RGo f1 f2 -> RKo f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1) /\ HR f1 (fst r1)) (gzungetc ops1 gfuel c f1) (gzungetc ops2 gfuel c f2).
Proof.
  intros f1 f2 c H K. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, K; unfold gzungetc.
  - (* zlib 1.4: the mode test comes first; past it the handle meets [RK] *)
    rewrite <- (rc_mode _ _ (rg_c _ _ _ _ H)).
    destruct (negb (g_mode g1 =? GZ_READ)) eqn:Em.
    + rapi.
    + assert (Hm1 : g_mode g1 = GZ_READ) by (apply negb_false_iff, Z.eqb_eq in Em; exact Em).
      pose proof (K Hm1) as K1. rapi.
  - rapi.
Qed.

(** The loop's recursive call: its post names its own start state, so weaken it to the caller's. *)
Local Ltac rIHgets IH :=
  try rhyp; repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end;
  eapply (rh_mono _ _ _ _ _ RH); [eapply IH; [rsideA | rkA | rsideA | rsideA] |];
  let a := fresh "a" in let b := fresh "b" in let Hr := fresh "Hr" in let Hab := fresh "Hab" in
  let Ka := fresh "Ka" in let Ma := fresh "Ma" in
  intros a b Hr; cbv beta in Hr |- *; destruct Hr as (Hab & Ka & Ma);
  split; [exact Hab | split; [exact Ka | rewrite Ma; gsimp; first [reflexivity | congruence | assumption]]].

(** gzgets' copy loop: up to a newline or [left] bytes. *)
Lemma R_gzgets_loop : forall n (g1 : G1) (g2 : G2) left acc, RG g1 g2 -> RK g1 -> g_mode g1 = GZ_READ -> 0 < left ->
  RM (fun r1 r2 => Rprod (Rprod RG eq) eq r1 r2 /\ RK (fst (fst r1)) /\ g_mode (fst (fst r1)) = g_mode g1)
     (gzgets_loop ops1 gfuel n g1 left acc) (gzgets_loop ops2 gfuel n g2 left acc).
Proof.
  induction n as [|n IH]; intros g1 g2 left acc H K Hm Hl; cbn [gzgets_loop].
  - runr.
  - rwalk ltac:(first [rcA | rIHgets IH]) nrm0.
    all: try (match goal with |- context [lsub (b_data (g_out ?b)) (x_next (g_x ?a)) ?k] =>
                match goal with H' : MRel.RG _ _ a b |- _ =>
                  rewrite <- (out_win_lsub _ _ a b k H' ltac:(first [assumption | congruence]) ltac:(rarithR)) end end).
    all: rwalk ltac:(first [rcA]) nrm0.
    all: try rfindA.
    all: try (rIHgets IH).
    all: try rfinA.
    all: rdbg.
Qed.

Lemma R_gzgets : forall (f1 : option G1) (f2 : option G2) len, RGo f1 f2 -> RKo f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1) /\ HR f1 (fst r1)) (gzgets ops1 gfuel f1 len) (gzgets ops2 gfuel f2 len).
Proof.
  intros f1 f2 len H K. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, K; unfold gzgets;
    cbv beta; rwalk ltac:(first [rcA | eapply R_gzgets_loop; [rsideA | rkA | rsideA | rsideA]]) nrm_R;
    try rfinA; rdbg.
Qed.

Lemma R_gzdirect : forall (f1 : option G1) (f2 : option G2), RGo f1 f2 -> RKo f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1) /\ HR f1 (fst r1)) (gzdirect ops1 gfuel f1) (gzdirect ops2 gfuel f2).
Proof.
  intros f1 f2 H K. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, K;
    unfold gzdirect, gz_skip_have; rapi.
Qed.

Lemma R_gzclose_r : forall (f1 : option G1) (f2 : option G2), RGo f1 f2 -> RKo f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1) /\ HR f1 (fst r1)) (gzclose_r ops1 f1) (gzclose_r ops2 f2).
Proof.
  intros f1 f2 H K. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, K; unfold gzclose_r; rapi.
Qed.

End API.
