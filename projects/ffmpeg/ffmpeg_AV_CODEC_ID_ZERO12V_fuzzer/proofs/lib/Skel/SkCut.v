(* SPDX-License-Identifier: MIT *)
(* zero12v-pipe3 SCRATCH (B155 link 3; PLAYBOOK rule 9): ported from runs/aura2-walks2-root/theories/Harness/Boundaries/SkCut.v by the installed
   retarget_decoder_next.py --add (tag Aura2=ZERO12V; literal decisions runs/zero12v-pipe3/port/a2-z12-decisions2.json) and
   runs/zero12v-pipe3/scripts/fix_names.py (AURA2 rule-table modules -> Codec.Rule.Z12Check / Z12Inst; a2_ -> z12_).  Run
   names 'zero12v-skel*', 'zero12v-walks*', 'zero12v-entry*' in the comments below are AURA2's runs (aura2-...), renamed by
   the tag pass; AURA2 job / certificate names in comments describe AURA2's data, not ZERO12V's. *)
(* Written by Trevor Hansen, 2026-11, for the boundaries-first skeleton of ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.
   SkCut: the generic cut-point graph.  No kit imports: everything here is about an abstract world W, a claim Good
   that every boundary must deliver, boundary statements at_, and a measure into a well-founded order.

   - Piece b es: "from any state at boundary b, the code reaches (a state at) one of the boundaries es with a smaller
     measure, or finishes on its own".  It is stated in continuation form: given that Good holds at every state of
     every end boundary whose measure is below the current one, Good holds now.  This is exactly the semantics the
     driver soundness theorems give to their targets (DrvJ2Sound.tcompK: TJU = a boundary, TLU = a loop head with
     its rank), so a piece can be discharged by a checked certificate whose goto targets are es.
   - cut_sound: if every boundary's piece holds, Good holds at every boundary.  Well-founded induction; this is the
     only place where loops are argued.
   - Function contracts in the same continuation form (fc), for an abstract "realizes" relation rz between states and
     continuation sets: call_piece turns a contract into a piece of the caller's graph given the two composition
     facts (the call state gives the callee's precondition; the postcondition, with the call state, gives one of the
     caller's return boundaries with a smaller measure).  fc_of_graph builds a contract from a graph over pairs
     (entry state, current state), so a function's own body is skeletonised the same way. *)
From Stdlib Require Import List Arith Lia Wellfounded Relations.
Import ListNotations.

(* ---------- a lexicographic measure on nat * (nat * nat) ---------- *)
Definition lt3 (p q : nat * (nat * nat)) : Prop :=
  fst p < fst q \/ (fst p = fst q /\ (fst (snd p) < fst (snd q) \/ (fst (snd p) = fst (snd q) /\ snd (snd p) < snd (snd q)))).

Lemma lt3_wf : well_founded lt3.
Proof.
intros [a [b c]]. revert b c. induction a as [a IHa] using lt_wf_ind. intros b. induction b as [b IHb] using lt_wf_ind.
intros c. induction c as [c IHc] using lt_wf_ind. constructor. intros [a' [b' c']] H. unfold lt3 in H; cbn in H.
destruct H as [H | [-> [H | [-> H]]]].
- exact (IHa a' H b' c').
- exact (IHb b' H c').
- exact (IHc c' H).
Qed.

(* ---------- the graph ---------- *)
Section Cut.
Variable W : Type.
Variable Good : W -> Prop.
Variable Bnd : Type.
Variable at_ : Bnd -> W -> Prop.
Variable M : Type.
Variable R : M -> M -> Prop.
Hypothesis R_wf : well_founded R.
Variable mu : Bnd -> W -> M.

(* Good at every state of boundary b' whose measure is below m *)
Definition below (m : M) (b' : Bnd) : Prop := forall w', at_ b' w' -> R (mu b' w') m -> Good w'.

(* es is the set of end boundaries (a predicate, so that indexed families such as "the head with a smaller rank"
   can be named); for a finite list l use (fun b' => In b' l) *)
Definition Piece (b : Bnd) (es : Bnd -> Prop) : Prop :=
  forall w, at_ b w -> (forall b', es b' -> below (mu b w) b') -> Good w.

Variable ends : Bnd -> Bnd -> Prop.

Theorem cut_sound : (forall b, Piece b (ends b)) -> forall b w, at_ b w -> Good w.
Proof.
intros HP.
assert (H : forall m b w, mu b w = m -> at_ b w -> Good w).
{ intros m. induction m as [m IH] using (well_founded_induction R_wf).
  intros b w Hm Hat. apply (HP b w Hat). intros b' _ w' Hat' HR. subst m. exact (IH _ HR b' w' eq_refl Hat'). }
intros b w Hat. exact (H _ b w eq_refl Hat).
Qed.

(* a piece may name more ends than it uses, and the ends may be listed in any order *)
Lemma Piece_mono : forall b (es es' : Bnd -> Prop), (forall x, es x -> es' x) -> Piece b es -> Piece b es'.
Proof. intros b es es' Hi HP w Hat Hb. apply (HP w Hat). intros b' Hin. exact (Hb b' (Hi b' Hin)). Qed.

(* a boundary whose statement implies Good on its own is a leaf (for example the harness's return) *)
Lemma Piece_leaf : forall b (es : Bnd -> Prop), (forall w, at_ b w -> Good w) -> Piece b es.
Proof. intros b es H w Hat _. exact (H w Hat). Qed.

(* a zero-instruction piece: the statement at b implies the statement at b' with a smaller measure *)
Lemma Piece_imp : forall b b' (es : Bnd -> Prop), es b' ->
  (forall w, at_ b w -> at_ b' w /\ R (mu b' w) (mu b w)) -> Piece b es.
Proof. intros b b' es Hin H w Hat Hb. destruct (H w Hat) as [H1 H2]. exact (Hb b' Hin w H1 H2). Qed.
End Cut.

(* ---------- function contracts in continuation form ---------- *)
Section Fn.
Variable St : Type.                      (* machine configurations *)
Variable TS : Type.                      (* continuation sets *)
Variable rz : St -> TS -> Prop.          (* "realizes": every run from s stays in T *)

(* the callee meets (Pre, Post): for every continuation T, if T is realized from every post state, it is realized
   from the pre state.  Same shape as the earlier pilot's DrvFRet.fc_holds and the kit's lib_contract_xr. *)
Definition fc (Pre : St -> Prop) (Post : St -> St -> Prop) : Prop :=
  forall T s, Pre s -> (forall s', Post s s' -> rz s' T) -> rz s T.

(* use at a call: a contract gives a piece of the caller's graph *)
Theorem call_piece : forall (Pre : St -> Prop) (Post : St -> St -> Prop) (T : TS)
  (Bnd : Type) (at_ : Bnd -> St -> Prop) (M : Type) (R : M -> M -> Prop) (mu : Bnd -> St -> M) (b : Bnd) (es : Bnd -> Prop),
  fc Pre Post ->
  (forall s, at_ b s -> Pre s) ->
  (forall s s', at_ b s -> Post s s' -> exists b', es b' /\ at_ b' s' /\ R (mu b' s') (mu b s)) ->
  Piece St (fun s => rz s T) Bnd at_ M R mu b es.
Proof.
intros Pre Post T Bnd at_ M R mu b es HF HPre HPost s Hat Hb.
apply (HF T s (HPre s Hat)). intros s' Hs'. destruct (HPost s s' Hat Hs') as (b' & Hin & Hat' & HR).
exact (Hb b' Hin s' Hat' HR).
Qed.

(* a contract from the callee's own graph.  The world is (entry state, current state); the claim at a state is "if T
   is realized after every post of the entry, it is realized from here"; the entry boundary is "current = entry and
   Pre"; the exit boundary is "Post entry current" (a leaf). *)
Section FG.
Variables (Pre : St -> Prop) (Post : St -> St -> Prop).
Variable Bnd : Type.
Variable at_ : Bnd -> St * St -> Prop.
Variable M : Type.
Variable R : M -> M -> Prop.
Hypothesis R_wf : well_founded R.
Variable mu : Bnd -> St * St -> M.
Variable ends : Bnd -> Bnd -> Prop.
Variables (ENTRY : Bnd).
Hypothesis ENTRY_ok : forall s, Pre s -> at_ ENTRY (s, s).
Definition GoodF (T : TS) (w : St * St) : Prop := (forall s', Post (fst w) s' -> rz s' T) -> rz (snd w) T.

Theorem fc_of_graph : (forall T b, Piece (St * St) (GoodF T) Bnd at_ M R mu b (ends b)) -> fc Pre Post.
Proof.
intros HP T s Hpre K. exact (cut_sound (St * St) (GoodF T) Bnd at_ M R R_wf mu ends (HP T) ENTRY (s, s) (ENTRY_ok s Hpre) K).
Qed.

(* the exit boundary of a function graph is a leaf *)
Lemma exit_leaf : forall T b (es : Bnd -> Prop), (forall w, at_ b w -> Post (fst w) (snd w)) -> Piece (St * St) (GoodF T) Bnd at_ M R mu b es.
Proof. intros T b es H w Hat _ K. exact (K (snd w) (H w Hat)). Qed.

(* a callee contract used inside a function graph (the frame of the caller's own entry is carried along) *)
Theorem call_pieceF : forall (Pre' : St -> Prop) (Post' : St -> St -> Prop) T b (es : Bnd -> Prop),
  fc Pre' Post' ->
  (forall w, at_ b w -> Pre' (snd w)) ->
  (forall w s', at_ b w -> Post' (snd w) s' -> exists b', es b' /\ at_ b' (fst w, s') /\ R (mu b' (fst w, s')) (mu b w)) ->
  Piece (St * St) (GoodF T) Bnd at_ M R mu b es.
Proof.
intros Pre' Post' T b es HF HPre HPost w Hat Hb K.
apply (HF T (snd w) (HPre w Hat)). intros s' Hs'. destruct (HPost w s' Hat Hs') as (b' & Hin & Hat' & HR).
exact (Hb b' Hin (fst w, s') Hat' HR K).
Qed.
End FG.
End Fn.

Print Assumptions cut_sound.
Print Assumptions call_piece.
Print Assumptions fc_of_graph.
