(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MRel MRelO MRelW.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* gzvprintf after the pending seek                                          *)
(* ------------------------------------------------------------------------- *)

Section Tail.
Context {M : Type -> Type} {ptr DS IS : Type}.
Variable ops : gz_ops M ptr DS IS.
Variable gfuel : nat.
Local Notation G := (gzst ptr DS IS).
Local Notation ret := (gret ops).
Local Notation "' p <- m ;; k" := (gbind ops m (fun x => match x with p => k end))
  (at level 61, p pattern, m at next level, right associativity).

(** From next_in's reset on ([g2]: next_in at the start of [in], or input pending there); [o] is vsnprintf's
    output. *)
Definition vp_core (g2 : G) (o : option (list Z)) : M (option G * Z)%type :=
  let nx := in_off g2 + s_ain (g_strm g2) in
  let sz := g_size g2 in
  let inb1 := lset1 (lset1 (b_data (g_in g2)) (nx + sz - 1) 0) nx 0 in
  let '(inb2, len) :=
    match o with
    | None => (inb1, -1)
    | Some out => (lput inb1 nx (firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out ++ [0]), zlen out)
    end in
  let g3 := set_inb inb2 g2 in
  if (len =? 0) || (len <? 0) || (len >=? sz) || negb (lget inb2 (nx + sz - 1) =? 0) then
    ret (Some g3, 0)
  else
    let g4 := set_pos (x_pos (g_x g3) + len) (set_ain (s_ain (g_strm g3) + len) g3) in
    '(g5, vr5) <- gz_vacate ops gfuel g4 ;;
    if vr5 then
      let g6 := set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5) in
      gbind ops (if negb (g_again g6 =? 0) then gz_error ops g6 Z_BUF_ERROR (Some msg_stalled_printf) else ret g6)
        (fun g7 => ret (Some g7, g_err g7))
    else if negb (g_err g5 =? Z_OK) && (g_again g5 =? 0) then ret (Some g5, g_err g5)
    else ret (Some g5, len).

Definition vp_tail (g1 : G) (o : option (list Z)) : M (option G * Z)%type :=
  '(gv, vr) <- gz_vacate ops gfuel g1 ;;
  if negb (g_err gv =? Z_OK) && vr && negb (g_again gv =? 0) then
    gbind ops (gz_error ops gv Z_BUF_ERROR (Some msg_stalled_printf)) (fun gb => ret (Some gb, g_err gb))
  else if negb (g_err gv =? Z_OK) && (g_again gv =? 0) then ret (Some gv, g_err gv)
  else vp_core (if s_ain (g_strm gv) =? 0 then set_src (SrcIn 0) gv else gv) o.

Lemma gzvprintf_tail : forall f fmt args, gzvprintf ops gfuel f fmt args =
  match f with
  | None => ret (None, Z_STREAM_ERROR)
  | Some ga =>
      if not_writing ga then ret (Some ga, Z_STREAM_ERROR)
      else
        gbind ops (gz_error ops ga Z_OK None) (fun g =>
          '(g0, r0) <- (if g_size g =? 0 then gz_init ops g else ret (g, 0)) ;;
          if r0 =? -1 then ret (Some g0, g_err g0)
          else
            '(g1, r1) <- gz_seek_pending ops gfuel g0 ;;
            if r1 =? -1 then ret (Some g1, g_err g1)
            else vp_tail g1 (gvsnprintf ops fmt args))
  end.
Proof. reflexivity. Qed.

End Tail.

Arguments vp_core : simpl never.
Arguments vp_tail : simpl never.

(* ------------------------------------------------------------------------- *)
(* The rules                                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma length_lput_eq : forall l1 l2 off bs, length l1 = length l2 -> length (lput l1 off bs) = length (lput l2 off bs).
Proof. intros l1 l2 off bs E. unfold lput. rewrite !length_app, !length_firstn, !length_skipn. lia. Qed.

(** Two related states' [in] buffers have one length. *)
Ltac rlen_eq :=
  gsimp;
  match goal with
  | H : MRel.RG _ _ ?a ?b |- length (b_data (g_in ?a)) = length (b_data (g_in ?b)) => exact (proj1 (rg_in _ _ _ _ H))
  | H : MRel.RG _ _ ?a ?b |- length (b_data (g_in ?b)) = length (b_data (g_in ?a)) =>
      exact (eq_sym (proj1 (rg_in _ _ _ _ H)))
  end.

(** gzvprintf's test of the byte at next_in + avail_in + size - 1: the reference's side reads the plain side's
    term (both wrote the byte tested). *)
Ltac rwalk_norm ::=
  match goal with |- _ ?m1 ?m2 =>
    first [ match m2 with context [lget (lput (lset1 (lset1 ?d2 ?q 0) ?nx 0) ?nx ?bs) ?q] =>
            match m1 with context [lget (lput (lset1 (lset1 ?d1 ?q 0) ?nx 0) ?nx ?bs) ?q] =>
              lazymatch d1 with d2 => fail | _ => rewrite (lget_vp_eq d2 d1 q nx bs) by rlen_eq end
            end end
          | match m2 with context [lget (lset1 (lset1 ?d2 ?q 0) ?nx 0) ?q] =>
            match m1 with context [lget (lset1 (lset1 ?d1 ?q 0) ?nx 0) ?q] =>
              lazymatch d1 with d2 => fail | _ => rewrite (lget_vp0_eq d2 d1 q nx) by rlen_eq end
            end end ]
  end.

(** A bound [_ <= length l] where [l] is [in] after writes: through the equations on [g_in] in the context. *)
Ltac rlen_put' :=
  match goal with |- (_ <= length _)%nat =>
    try match goal with Hg : g_in ?a = _ |- context [g_in ?a] => rewrite Hg end;
    try match goal with Hg : g_in ?a = _ |- context [g_in ?a] => rewrite Hg end;
    gsimp; unfold lset1;
    (* each write's length bound, from the outermost in: each bound posed shows the next list in *)
    repeat match goal with
    | |- context [length (lput ?l ?o ?b)] =>
        lazymatch goal with _ : (length l <= length (lput l o b))%nat |- _ => fail
        | _ => pose proof (length_lput_ge l o b) end
    | H : context [length (lput ?l ?o ?b)] |- _ =>
        lazymatch goal with _ : (length l <= length (lput l o b))%nat |- _ => fail
        | _ => pose proof (length_lput_ge l o b) end
    end;
    rmul2; rewrite ?zlen_app, ?zlen_one in *; rbounds; lia
  end.

(** Boolean comparisons in the context, as propositions (the walker's tests on lengths and sizes). *)
Ltac rcmp :=
  repeat match goal with
  | H : (_ || _) = false |- _ => apply orb_false_iff in H; destruct H
  | H : (?x <=? ?y) = true |- _ => apply Z.leb_le in H
  | H : (?x <=? ?y) = false |- _ => apply Z.leb_gt in H
  | H : (?x <? ?y) = true |- _ => apply Z.ltb_lt in H
  | H : (?x <? ?y) = false |- _ => apply Z.ltb_ge in H
  | H : (?x >? ?y) = true |- _ => apply Z.gtb_lt in H
  | H : (?x >? ?y) = false |- _ => rewrite Z.gtb_ltb in H; apply Z.ltb_ge in H
  | H : (?x >=? ?y) = true |- _ => rewrite Z.geb_leb in H; apply Z.leb_le in H
  | H : (?x >=? ?y) = false |- _ => rewrite Z.geb_leb in H; apply Z.leb_gt in H
  end.

(** An arithmetic fact about a state the walk reached: the implications in the context, gz_error's frame and the
    loops' [ssig] as equations, the sources unfolded, then arithmetic. *)
Ltac rvp_leaf :=
  rnu_prep; rtests; rcmp; rspec_with rprem2; rhyp; rmp; rtests; rcmp;
  repeat match goal with H : MRel.RG _ _ ?a _ |- _ =>
    lazymatch goal with _ : 0 <= soff a |- _ => fail | _ => pose proof (soff_nonneg a (rg_wf _ _ _ _ H)) end end;
  first [ assumption
        | rins_prep; unfold ins in *; autorewrite with gzv in *; unfold ssig, soff, ubuf in *;
          repeat match goal with H : (_, _) = (_, _) |- _ => injection H; clear H; intros end;
          repeat match goal with H : _ |- _ => progress gsimp_in H end;
          gsimp; rewrite ?zlen_app, ?zlen_one in *; rbounds; rarith ].

Ltac rgW_ext ::=
  first [ragree_put | rlen_put | rlen_put' | ruser_long | rnone0 | rnu | rins | (progress gsimp; rarith)].
Ltac rleaf_ext ::= first [rallin | rzok | rzokg | rzexp | rnu | rins | rvp_leaf].

(* ------------------------------------------------------------------------- *)
(* The buffer rules of a write handle whose input reaches into [in]'s second half *)
(* ------------------------------------------------------------------------- *)

(** WF's length of [in] after a write into it (GzM/MRelW1's rinlen, a section's tactic there). *)
Ltac rinlenP :=
  intros;
  match goal with |- (_ <= length (lput ?l ?o ?b))%nat => pose proof (length_lput_ge l o b) end;
  rmp; lia.

Section Bufs2.
Context {p1 p2 DS1 DS2 IS1 IS2 : Type}.
Variable RD : DS1 -> DS2 -> Prop.
Variable RI : IS1 -> IS2 -> Prop.
Local Notation G1 := (gzst p1 DS1 IS1).
Local Notation G2 := (gzst p2 DS2 IS2).
Local Notation RG := (RG RD RI).

(** GzM/MRelW1's RG_in_append on a write handle, up to 2 * size (gzprintf's output after the pending input). *)
Lemma RG_in_append_w : forall (g1 : G1) (g2 : G2) h1 h2 bs1 bs2 a1 a2, RG g1 g2 ->
  in_user g1 = false -> g_mode g1 <> GZ_READ -> h1 = in_off g1 + s_ain (g_strm g1) -> h1 = h2 -> bs1 = bs2 ->
  a1 = a2 -> 0 <= a1 - s_ain (g_strm g1) <= zlen bs1 -> h1 + (a1 - s_ain (g_strm g1)) <= 2 * g_size g1 ->
  a1 < 2 ^ 31 ->
  RG (set_ain a1 (set_inb (lput (b_data (g_in g1)) h1 bs1) g1))
     (set_ain a2 (set_inb (lput (b_data (g_in g2)) h2 bs2) g2)).
Proof.
  intros g1 g2 h h2 bs bs2 a a2 [C Hz Hi Ho W] Eu Hm Eh <- <- <- Ha Hroom Ha31.
  unfold in_user in Eu. destruct (s_src (g_strm g1)) as [off|bs0 o] eqn:Es; [|discriminate].
  assert (h = off + s_ain (g_strm g1)) by (rewrite Eh; unfold in_off; rewrite Es; reflexivity). subst h.
  pose proof (wf_off _ W off Es) as Hoff. pose proof (wf_ain _ W) as Hain. pose proof (wf_size _ W) as Hs.
  split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - gsimp. eapply agrees_mono; [apply agrees_lput; exact Hi|].
    intros i Hr. unfold in_rng, in_end in *. gsimp_in Hr. rewrite Es in *.
    destruct (Nat.lt_ge_cases i (Z.to_nat off + Z.to_nat (s_ain (g_strm g1)))) as [L|L]; [left; exact L|].
    right. unfold zlen in Ha. lia.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption; try lia.
    all: first [ intros ? ? E; rewrite Es in E; discriminate
               | intros o E Hm0; exfalso; exact (Hm Hm0)
               | intros o E; rewrite Es in E; inversion E; subst; lia
               | intros E; destruct (wf_fresh E) as [A B]; unfold in_end in A |- *; gsimp;
                 rewrite Es in A |- *; split; [lia | exact B]
               | rinlenP ].
Qed.

(** ... with [in]'s new bytes given by agreement (gzprintf's NULs before its output). *)
Lemma RG_in_append_agw : forall (g1 : G1) (g2 : G2) d1 d2 h1 h2 bs1 bs2 a1 a2, RG g1 g2 ->
  agrees (in_rng g1) d1 d2 -> (length (b_data (g_in g1)) <= length d1)%nat ->
  in_user g1 = false -> g_mode g1 <> GZ_READ -> h1 = in_off g1 + s_ain (g_strm g1) -> h1 = h2 -> bs1 = bs2 ->
  a1 = a2 -> 0 <= a1 - s_ain (g_strm g1) <= zlen bs1 -> h1 + (a1 - s_ain (g_strm g1)) <= 2 * g_size g1 ->
  a1 < 2 ^ 31 ->
  RG (set_ain a1 (set_inb (lput d1 h1 bs1) g1)) (set_ain a2 (set_inb (lput d2 h2 bs2) g2)).
Proof.
  intros g1 g2 d1 d2 h1 h2 bs1 bs2 a1 a2 H Ha Hl Eu Hm Eh E1 E2 E3 Hb Hr H31.
  pose proof (RG_inb RD RI g1 g2 d1 d2 H Ha Hl) as H'.
  change (RG (set_ain a1 (set_inb (lput (b_data (g_in (set_inb d1 g1))) h1 bs1) (set_inb d1 g1)))
             (set_ain a2 (set_inb (lput (b_data (g_in (set_inb d2 g2))) h2 bs2) (set_inb d2 g2)))).
  apply RG_in_append_w;
    [exact H' | exact Eu | exact Hm | exact Eh | exact E1 | exact E2 | exact E3 | exact Hb | exact Hr | exact H31].
Qed.

(** gz_vacate's [memmove(in, next_in, avail_in); next_in = in]: the pending bytes, moved to the start of [in], are
    the input again (both sides move the bytes both read: [in_avail]). *)
Lemma RG_vacate : forall (g1 : G1) (g2 : G2), RG g1 g2 -> in_user g1 = false -> g_mode g1 <> GZ_READ ->
  0 < g_size g1 ->
  RG (set_src (SrcIn 0)
        (set_inb (lput (b_data (g_in g1)) 0 (lsub (b_data (g_in g1)) (in_off g1) (s_ain (g_strm g1)))) g1))
     (set_src (SrcIn 0)
        (set_inb (lput (b_data (g_in g2)) 0 (lsub (b_data (g_in g2)) (in_off g1) (s_ain (g_strm g1)))) g2)).
Proof.
  intros g1 g2 H Eu Hm Hs. pose proof (in_avail_rg RD RI g1 g2 H) as Ea.
  destruct H as [C Hz Hi Ho W].
  unfold in_avail in Ea. rewrite <- (rc_src _ _ C), <- (rc_ain _ _ C) in Ea.
  revert Ea Eu. unfold in_user, in_off. destruct (s_src (g_strm g1)) as [off|bs0 o] eqn:Es; intros Ea Eu;
    [|discriminate Eu].
  rewrite Ea.
  pose proof (wf_off _ W off Es) as Hoff. pose proof (wf_ain _ W) as Hain. pose proof (wf_size _ W) as Hsz.
  pose proof (wf_inroomw _ W off Es) as Hr. pose proof (wf_inlen2 _ W Hm Hs) as Hl2.
  pose proof (length_lsub (b_data (g_in g1)) off (s_ain (g_strm g1))) as Ell.
  split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - gsimp. eapply agrees_mono; [apply agrees_lput; exact Hi|].
    intros i Hr'. unfold in_rng, in_end in Hr'. gsimp_in Hr'. right. lia.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption; try lia.
    all: first [ intros ? ? E; discriminate E
               | intros o E Hm0; exfalso; exact (Hm Hm0)
               | intros o E; inversion E; subst; lia
               | intros E; unfold in_end; gsimp; split; [lia | apply wf_fresh, E]
               | rinlenP ].
Qed.

End Bufs2.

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
    implications whose premise is a hypothesis, an equation or a stream fact; no fall-back to the library's rule. *)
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
Local Ltac rgW_ext ::= first [ ragree_put | rlen_put | rlen_put' | ruser_long | rnone0 | rnu_fast | rnu_c | rnu_r | rnu | rins_fast | rins_s | rins_r | rins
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
Section Printf.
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
(** GzM/MRelWA's invariant of a write handle (zlib 1.4): next_in in [in], the input in its first half. *)
Local Notation IOK f :=
  (match f with
   | Some g => g_mode g = GZ_WRITE -> in_user g = false /\ ins g
   | None => True
   end).
Local Notation HF f f' :=
  (match f, f' with
   | Some g, Some g' => g_mode g' = g_mode g /\ (g_mode g = GZ_READ -> g' = g)
   | None, Some _ => False
   | _, None => True
   end).
(** What gzvprintf's part after the seek gives: the handle, still writing. *)
Local Notation VP := (fun (r1 : option G1 * Z) (r2 : option G2 * Z) =>
  Ro RG r1 r2 /\ IOK (fst r1) /\ match fst r1 with Some h => g_mode h = GZ_WRITE | None => False end).

(** A premise about a state the walker built. *)
Local Ltac rszv :=
  first [ rsideW | assumption | req | (gsimp; rarith) | rnu | rins | rvp_leaf ].

(** gz_vacate: nothing to do while the input fits in the first half; else a gz_comp, and what a stall leaves is
    moved to the start.  The flag: the second half is still occupied.  The input never grows. *)
Lemma R_gz_vacate : forall (g1 : G1) (g2 : G2), RG g1 g2 -> g_mode g1 <> GZ_READ -> in_user g1 = false ->
  0 < g_size g1 ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ g_mode (fst r1) = g_mode g1 /\ in_user (fst r1) = false
                   /\ g_size (fst r1) = g_size g1
                   /\ (snd r1 = false -> ins (fst r1))
                   /\ (snd r1 = true -> g_size (fst r1) < s_ain (g_strm (fst r1)))
                   /\ soff (fst r1) + s_ain (g_strm (fst r1)) <= soff g1 + s_ain (g_strm g1))
     (gz_vacate ops1 gfuel g1) (gz_vacate ops2 gfuel g2).
Proof.
  intros g1 g2 H Hm Hnu Hs. pose proof (in_off_soff _ Hnu) as Eos. unfold gz_vacate.
  rwalk ltac:(eapply (R_gz_comp_nf RH gfuel); rsideW) nrm_W.
  all: repeat match goal with Hc : g_size _ <> 0 -> _ |- _ => specialize (Hc ltac:(simpl; lia)) end; rhyp.
  (* the moved state's relation, by RG_vacate (the setter rules would take the reset of next_in for an empty input) *)
  all: try match goal with
       | HR : MRel.RG _ _ ?a ?b |- context [lsub (b_data (g_in ?a)) (in_off ?a) (s_ain (g_strm ?a))] =>
           pose proof (RG_vacate RD RI a b HR ltac:(rnu) ltac:(gsimp; rarith) ltac:(gsimp; rarith))
       end.
  3: try rfinW_e; rdone.
  2: try rfinW_e; rdone.
  1: try rfinW_e; rdone.
Qed.

(** The relation of the state after the formatted bytes were counted in (it may reach into the second half). *)
Local Ltac rvq :=
  first [ reflexivity | assumption | req
        | (rtests; rcmp; rewrite ?zlen_app, ?zlen_one in *; rbounds; rarith) ].
Local Ltac rg4 :=
  eapply RG_pos;
    [ eapply RG_in_append_agw;
        [ eassumption | ragree_put | first [rlen_put | rlen_put'] | assumption | assumption
        | rvq | rvq | rvq | rvq | rvq | rvq | rvq ]
    | rvq ].

(** The calls gzvprintf's parts make, with their side goals. *)
Local Ltac rcV :=
  let H := rh_of in
  first [ match goal with |- _ (gz_error _ _ ?e _) _ =>
            let Hn := fresh "Hn" in assert (Hn : e <> Z_OK) by rerr_ne;
            eapply (R_gz_error_ne H); [rsideW | rsideW | rsideW | exact Hn]
          end
        | eapply (R_gz_error_f H); rsideW
        | eapply R_gz_vacate; [first [rg4 | rsideW] | rszv | rszv | rszv] ].

(** From next_in in [in] with the input in the first half: the output lands after the pending input (it may reach
    into the second half), then the second half is vacated. *)
Lemma R_vp_core : forall (g : G1) (g' : G2) o, RG g g' -> in_user g = false -> ins g -> g_mode g = GZ_WRITE ->
  0 < g_size g -> RM VP (vp_core ops1 gfuel g o) (vp_core ops2 gfuel g' o).
Proof.
  intros g g' o H Hnu HI Hm Hs. pose proof (rg_wf _ _ _ _ H) as W.
  pose proof (in_room _ W Hnu) as [Ho0 Hr2]. pose proof (in_off_soff _ Hnu) as Eos.
  assert (Hr : in_off g + s_ain (g_strm g) <= g_size g) by (rewrite Eos; exact HI).
  assert (Hmr : g_mode g <> GZ_READ) by (rewrite Hm; unfold GZ_WRITE, GZ_READ; lia).
  pose proof (wf_inlen2 _ W Hmr Hs) as Hl2.
  assert (Hs0 : g_size g <> 0) by lia.
  unfold vp_core. rewrite (in_off_rg _ _ _ _ H). destruct o as [out|]; cbv zeta.
  2: rwalk rcV nrm_W.
  1: rwalk rcV nrm_W.
  all: rhyp.
  6: try rfinW_e; rdone.
  5: try rfinW_e; rdone.
  4: try rfinW_e; rdone.
  3: try rfinW_e; rdone.
  2: try rfinW_e; rdone.
  1: try rfinW_e; rdone.
Qed.

(** From the state the seek left: the input fits in the first half, so the first gz_vacate has nothing to do;
    next_in is reset to [in] when nothing is pending. *)
Lemma R_vp_tail : forall (g1 : G1) (g2 : G2) o, RG g1 g2 -> g_mode g1 = GZ_WRITE -> 0 < g_size g1 ->
  in_user g1 = false -> ins g1 -> RM VP (vp_tail ops1 gfuel g1 o) (vp_tail ops2 gfuel g2 o).
Proof.
  intros g1 g2 o H Hm Hs Hnu HI. unfold vp_tail, gz_vacate.
  assert (Et : (in_off g1 + s_ain (g_strm g1) <=? g_size g1) = true)
    by (apply Z.leb_le; rewrite (in_off_soff _ Hnu); exact HI).
  rsync. rewrite !Et. cbv iota.
  destruct (Z.eqb_spec (s_ain (g_strm g1)) 0) as [Ea|Ea].
  all: apply (rh_bind _ _ _ _ _ RH _ _ _ _ (fun x y => x = (g1, false) /\ y = (g2, false)));
         [ apply (rh_ret _ _ _ _ _ RH); split; reflexivity | intros ? ? [? ?]; subst ].
  all: cbv beta iota; rewrite !andb_false_r; cbn [andb].
  2: rwalk ltac:(first [ rcV | eapply R_vp_core; [rszv | rszv | rszv | rszv | rszv] ]) nrm_W.
  1: rwalk ltac:(first [ rcV | eapply R_vp_core; [rszv | rszv | rszv | rszv | rszv] ]) nrm_W.
  all: rhyp.
  all: try rfinW_e; rdone.
Qed.

(** GzM/MRelWA's local tactics, again. *)
Local Ltac rcA :=
  let H := rh_of in
  first [ match goal with |- _ (gz_error _ _ ?e _) _ =>
            let Hn := fresh "Hn" in assert (Hn : e <> Z_OK) by rerr_ne;
            eapply (R_gz_error_ne H); [rsideW | rsideW | rsideW | exact Hn]
          end
        | eapply (R_gz_error_f H); rsideW
        | eapply (R_gz_seek_pending RH gfuel); [rsideW | rszv]
        | eapply (R_gz_init RH); rsideW
        | eapply R_vp_tail; [rsideW | first [req | rarith] | rarith | rszv | rszv] ].
Local Ltac rwriting H HI :=
  match type of H with RG ?g1 ?g2 =>
    rewrite (not_writing_rg _ _ H);
    let Enw := fresh "Enw" in let EwM := fresh "EwM" in let EwE := fresh "EwE" in
    destruct (not_writing g1) eqn:Enw; cbv iota;
    [ | destruct (not_writing_false _ Enw) as [EwM EwE]; specialize (HI EwM);
        let HIu := fresh "HIu" in let HIi := fresh "HIi" in destruct HI as [HIu HIi] ]
  end.

Lemma R_gzprintf : forall (f1 : option G1) (f2 : option G2) fmt args, RGo RD RI f1 f2 -> IOK f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ IOK (fst r1) /\ HF f1 (fst r1))
     (gzprintf ops1 gfuel f1 fmt args) (gzprintf ops2 gfuel f2 fmt args).
Proof.
  intros f1 f2 fmt args H HI. unfold gzprintf. rewrite (gzvprintf_tail ops1), (gzvprintf_tail ops2).
  rewrite <- (rh_vsnprintf _ _ _ _ _ RH).
  destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, HI.
  - rwriting H HI.
    + rwalk rcA nrm_W; try rfinW_e; rdone.
    + rwalk rcA nrm_W; try rfinW_e; rdone.
  - rwalk rcA nrm_W; try rfinW_e; rdone.
Qed.

End Printf.
