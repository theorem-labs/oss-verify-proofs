(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/example_large_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanCheckSplit.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147: check takes no CONFIG_RSEQ argument here, and leaf_ok_fast, the leaf test on check_fast2, is added. *)
(** * AsanCheckSplit — cutting an AsanPlan [check] certificate into pieces.

    A startup certificate is one VM evaluation [check ... FUEL None cs0 plan
    = COk sh].  This file proves the equations that let the evaluation be
    checked in pieces, each its own VM certificate, with the statement
    unchanged:

    - [lstep_check]: one LINEAR plan node (one that checks a single
      continuation from one new state, with the shape unchanged) moves the
      check to that state and continuation.  The new state is read off
      [check] itself: with fuel 1 the check stops at the continuation and
      returns [CErr 0 k cs'], which carries the state.
    - [lrun_check] / [lstate_check]: [n] linear steps ([lrun]).
    - [case2_pick]: a [PCase2] node whose two branches ([c2pick]) check to
      the same shape is that shape.
    - [via_split]: a [PVia] node from its join part (checked from the join
      state) and its arms (checked under the join context).
    - [tree_cert]: a cut tree ([ctree]) of those nodes; each leaf, reached
      by walking the tree ([nav]), is checked on its own ([leaf_ok]), and the
      leaves together give the whole check.  Each leaf is one certificate
      file.

    Generic over every parameter of [check], so it serves every certificate
    of the AsanPlan family. *)

From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.leptonica.pix_orient_fuzzer.lib.K5.AS Require Import PropExec AxSymExec3 AsanPlanCore AsanPlan
  AsanPlanSound.
From OSSVerify.Proofs.leptonica.pix_orient_fuzzer.lib.K5.AS Require AsanPlanFast AsanPlanFast2.
Import ListNotations. Import AX2. Import AP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Section Split.
Variable segs : list Segment.
Variable IT : itab.
Variable A : atable.
Variable nx0 : nat.
Variable LIMIT : Z.
Variable XN : nat -> list expr -> acs -> option acs.
Variable XE : nat -> list expr -> acs -> option (Z * list spiece * acs).
Variable XB : nat -> list expr -> acs -> option (acs * acs).
Variable HS : nat -> option acs.
Variable KC : nat.
Variable bfuel : nat.

Local Notation chk := (check segs IT A nx0 LIMIT XN XE XB HS KC bfuel).

(** The nodes whose check is [match node cs with Some cs' => check f cs' k |
    None => CErr _ p cs end] (possibly behind a test that fails with a
    nonzero code): one continuation, the shape passed through. *)
Definition is_linear (p : plan) : bool :=
  match p with
  | PRun _ _ | PShDisj _ _ _ _ _ | PFact _ _ | PJoin _ _ _ _ | PForget _ _
  | PDropRange _ _ _ | PGcKeep _ _ | PBump _ _ | PHavoc _ _ | PHavocBig _ _
  | PFresh _ _ _ _ | PSys _ _ | PMmap _ _ | PMmapIn _ _ _ | PMmapInH _ _ _
  | PMprotect _ _ | PX _ _ _ | PHavocCell _ _ _ | PFreshAnd _ _ | PVisSlice _ _ _
  | PKWrJoin _ _ _ _ _ _ _ | PIntroW _ _ _ | PCaseDisjJ _ _ _ _ _ | PExt _ _ _
  | PFog _ _ _ | PFogNew _ _ _ | PGhost _ _ _ | PUnvis _ _ _ | PHavocBrk _ _ _
  | PIntro _ _ _ | PRename _ _ | PCompact _ | PAbstractCell _ _ _
  | PHavocWords _ _ | PRespell _ _ _ | PDiamond _ _ _ => true
  | _ => false
  end.

Lemma lstep_check : forall f lc cs p cs' k,
  is_linear p = true ->
  chk 1 lc cs p = CErr 0 k cs' ->
  chk (S f) lc cs p = chk f lc cs' k.
Proof.
  intros f lc cs p cs' k Hl.
  destruct p; try discriminate Hl; clear Hl;
    cbn [check]; cbv zeta;
    repeat match goal with |- context [match ?X with _ => _ end] =>
      lazymatch X with
      | context [check] => fail
      | _ => destruct X
      end
    end;
    cbn [check]; intros H; try discriminate H;
    injection H; intros; subst; reflexivity.
Qed.

(** One linear step and [n] of them. *)
Definition lstep (lc : option loopctx) (cs : acs) (p : plan) : option (acs * plan) :=
  if is_linear p then
    match chk 1 lc cs p with
    | CErr Z0 k cs' => Some (cs', k)
    | _ => None
    end
  else None.

Lemma lstep_ok : forall f lc cs p cs' k,
  lstep lc cs p = Some (cs', k) -> chk (S f) lc cs p = chk f lc cs' k.
Proof.
  intros f lc cs p cs' k H. unfold lstep in H.
  destruct (is_linear p) eqn:Hl; [|discriminate H].
  destruct (chk 1 lc cs p) as [s|[| |] k0 cs0] eqn:E; try discriminate H.
  injection H; intros; subst. exact (lstep_check _ _ _ _ _ _ Hl E).
Qed.

Fixpoint lrun (n : nat) (lc : option loopctx) (cs : acs) (p : plan) : option (acs * plan) :=
  match n with
  | O => Some (cs, p)
  | S n' =>
      match lstep lc cs p with
      | Some (cs', k) => lrun n' lc cs' k
      | None => None
      end
  end.

Lemma lrun_check : forall n f lc cs p cs' p',
  lrun n lc cs p = Some (cs', p') -> chk (n + f) lc cs p = chk f lc cs' p'.
Proof.
  induction n as [|n IH]; intros f lc cs p cs' p' H.
  - cbn [lrun] in H. injection H as <- <-. reflexivity.
  - cbn [lrun] in H. destruct (lstep lc cs p) as [[c k]|] eqn:E; [|discriminate].
    rewrite Nat.add_succ_l, (lstep_ok (n + f) lc cs p c k E). exact (IH f lc c k cs' p' H).
Qed.

(** The plan after [n] linear steps does not depend on the states. *)
Definition lkont (p : plan) : plan :=
  match p with
  | PRun _ k | PShDisj _ _ _ _ k | PFact _ k | PJoin _ _ _ k | PForget _ k
  | PDropRange _ _ k | PGcKeep _ k | PBump _ k | PHavoc _ k | PHavocBig _ k
  | PFresh _ _ _ k | PSys _ k | PX _ _ k | PHavocCell _ _ k | PFreshAnd _ k
  | PVisSlice _ _ k | PKWrJoin _ _ _ _ _ _ k | PIntroW _ _ k | PCaseDisjJ _ _ _ _ k
  | PExt _ _ k | PFog _ _ k | PFogNew _ _ k | PGhost _ _ k | PUnvis _ _ k
  | PHavocBrk _ _ k | PIntro _ _ k | PRename _ k | PCompact k | PAbstractCell _ _ k
  | PHavocWords _ k | PRespell _ _ k | PDiamond _ _ k => k
  | PMmap _ kb | PMprotect _ kb => kb
  | PMmapIn _ kb _ | PMmapInH _ kb _ => kb
  | _ => p
  end.

Fixpoint lskip (n : nat) (p : plan) : plan :=
  match n with O => p | S n' => lskip n' (lkont p) end.

Lemma lstep_kont : forall lc cs p cs' k, lstep lc cs p = Some (cs', k) -> k = lkont p.
Proof.
  intros lc cs p cs' k H. unfold lstep in H.
  destruct (is_linear p) eqn:Hl; [|discriminate H].
  destruct (chk 1 lc cs p) as [s|[| |] k0 cs0] eqn:E; try discriminate H.
  injection H; clear H; intros; subst. revert E.
  destruct p; try discriminate Hl; clear Hl;
    cbn [check lkont]; cbv zeta;
    repeat match goal with |- context [match ?X with _ => _ end] =>
      lazymatch X with
      | context [check] => fail
      | _ => destruct X
      end
    end;
    cbn [check]; intros H; try discriminate H;
    injection H; intros; subst; reflexivity.
Qed.

Lemma lrun_kont : forall n lc cs p cs' p', lrun n lc cs p = Some (cs', p') -> p' = lskip n p.
Proof.
  induction n as [|n IH]; intros lc cs p cs' p' H.
  - cbn [lrun] in H. injection H as _ <-. reflexivity.
  - cbn [lrun] in H. destruct (lstep lc cs p) as [[c k]|] eqn:E; [|discriminate].
    cbn [lskip]. rewrite <- (lstep_kont lc cs p c k E). exact (IH lc c k cs' p' H).
Qed.

(** The state part alone (what a piece's certificate states). *)
Definition lstate (n : nat) (lc : option loopctx) (cs : acs) (p : plan) : option acs :=
  option_map fst (lrun n lc cs p).

Lemma lstate_check : forall n f lc cs p cs',
  lstate n lc cs p = Some cs' -> chk (n + f) lc cs p = chk f lc cs' (lskip n p).
Proof.
  intros n f lc cs p cs' H. unfold lstate in H.
  destruct (lrun n lc cs p) as [[c k]|] eqn:E; [|discriminate].
  cbn [option_map fst] in H. injection H as <-.
  rewrite (lrun_check n f lc cs p c k E), (lrun_kont n lc cs p c k E). reflexivity.
Qed.

Definition guard_ok (lc : option loopctx) (cs : acs) : bool :=
  match lc with Some c => Nat.leb (lc_bnd c) (nxt cs) | None => true end.

(** A [PCase2] node: the state and continuation of each branch. *)
Definition c2pick (lft : bool) (cs : acs) (p : plan) : option (acs * plan) :=
  match p with
  | PCase2 e mid k1 k2 =>
      match crange (kn cs) e with
      | Some (lo, hi) =>
          if (Z.leb lo mid && Z.ltb mid hi)%bool then
            let cs1 := set_kn cs (KRange e lo mid :: kn cs) in
            let cs2 := set_kn cs (KRange e (mid + 1) hi :: kn cs) in
            if (kn_contra (kn cs1) || kn_contra (kn cs2))%bool then None
            else if lft then Some (cs1, k1) else Some (cs2, k2)
          else None
      | None => None
      end
  | _ => None
  end.

Lemma case2_pick : forall f lc cs p c1 k1 c2 k2 s,
  guard_ok lc cs = true ->
  c2pick true cs p = Some (c1, k1) -> c2pick false cs p = Some (c2, k2) ->
  chk f lc c1 k1 = COk s -> chk f lc c2 k2 = COk s -> shape_eqb s s = true ->
  chk (S f) lc cs p = COk s.
Proof.
  intros f lc cs p c1 k1 c2 k2 s Hg HL HR H1 H2 Hs.
  destruct p; try discriminate HL.
  revert HL HR. unfold c2pick. cbn [check]. cbv zeta.
  unfold guard_ok in Hg. rewrite Hg. cbn [negb].
  destruct (crange (kn cs) e) as [[lo hi]|]; [|intros HL; discriminate HL].
  destruct (Z.leb lo mid && Z.ltb mid hi)%bool; cbn [negb]; [|intros HL; discriminate HL].
  destruct (kn_contra (kn (set_kn cs (KRange e lo mid :: kn cs)))); cbn [orb];
    [intros HL; discriminate HL|].
  destruct (kn_contra (kn (set_kn cs (KRange e (mid + 1) hi :: kn cs)))); cbn [orb];
    [intros HL; discriminate HL|].
  intros HL HR. injection HL as <- <-. injection HR as <- <-.
  rewrite H1, H2, Hs. reflexivity.
Qed.

(** A [PVia] node: the join part is checked from the join state [js], the
    arms from the current state under the join context. *)
Definition via_parts (p : plan) : option (nat * acs * nat * plan * plan) :=
  match p with PVia j js lo karms k => Some (j, js, lo, karms, k) | _ => None end.

Lemma via_parts_some : forall p j js lo karms k,
  via_parts p = Some (j, js, lo, karms, k) -> p = PVia j js lo karms k.
Proof. intros p j js lo karms k H. destruct p; try discriminate H. injection H; intros; subst. reflexivity. Qed.

Lemma via_split : forall f lc cs j js lo karms k sk s,
  guard_ok lc cs = true -> via_ok nx0 cs js lo = true ->
  chk f lc js k = COk sk -> chk f (Some (JC j js sk (nxt cs) lo)) cs karms = COk s ->
  chk (S f) lc cs (PVia j js lo karms k) = COk s.
Proof.
  intros f lc cs j js lo karms k sk s Hg Hv Hj Ha.
  cbn [check]. cbv zeta. unfold guard_ok in Hg. rewrite Hg. cbn [negb].
  rewrite Hv, Hj. exact Ha.
Qed.

(* ------------------------------------------------------------------------- *)
(* A cut tree: where the certificate is split, and the leaves to check        *)
(* ------------------------------------------------------------------------- *)

Inductive ctree : Type :=
| TLeaf
| TLin (n : nat) (t : ctree)
| TCase (tl tr : ctree)
| TVia (sk : shape) (tjs tarms : ctree).

Inductive navstep : Type := NLin (n : nat) | NCase (b : bool) | NViaJs | NViaArms (sk : shape).

(** Walk from a node to a leaf: the fuel, loop context, state and plan there. *)
Fixpoint nav (ps : list navstep) (f : nat) (lc : option loopctx) (cs : acs) (p : plan)
  : option (nat * option loopctx * acs * plan) :=
  match ps with
  | [] => Some (f, lc, cs, p)
  | NLin n :: r =>
      if Nat.leb n f then
        match lrun n lc cs p with Some (c, k) => nav r (f - n) lc c k | None => None end
      else None
  | NCase b :: r =>
      match f with
      | O => None
      | S f' =>
          if guard_ok lc cs then
            match c2pick b cs p with Some (c, k) => nav r f' lc c k | None => None end
          else None
      end
  | NViaJs :: r =>
      match f with
      | O => None
      | S f' =>
          if guard_ok lc cs then
            match via_parts p with
            | Some (j, js, lo, karms, k) => if via_ok nx0 cs js lo then nav r f' lc js k else None
            | None => None
            end
          else None
      end
  | NViaArms sk :: r =>
      match f with
      | O => None
      | S f' =>
          if guard_ok lc cs then
            match via_parts p with
            | Some (j, js, lo, karms, k) =>
                if via_ok nx0 cs js lo then nav r f' (Some (JC j js sk (nxt cs) lo)) cs karms else None
            | None => None
            end
          else None
      end
  end.

(** One leaf's certificate: walk there, then check to the expected shape. *)
Definition leaf_ok (ps : list navstep) (s : shape) (f : nat) (lc : option loopctx) (cs : acs) (p : plan)
  : bool :=
  match nav ps f lc cs p with
  | Some (f', lc', c, k) => match chk f' lc' c k with COk s' => shape_eqb s' s | CErr _ _ _ => false end
  | None => false
  end.

Fixpoint leaves (t : ctree) (s : shape) : list (list navstep * shape) :=
  match t with
  | TLeaf => [([], s)]
  | TLin n t' => map (fun q => (NLin n :: fst q, snd q)) (leaves t' s)
  | TCase tl tr =>
      map (fun q => (NCase true :: fst q, snd q)) (leaves tl s)
      ++ map (fun q => (NCase false :: fst q, snd q)) (leaves tr s)
  | TVia sk tjs tarms =>
      map (fun q => (NViaJs :: fst q, snd q)) (leaves tjs sk)
      ++ map (fun q => (NViaArms sk :: fst q, snd q)) (leaves tarms s)
  end.

Fixpoint shapes_ok (t : ctree) (s : shape) : bool :=
  match t with
  | TLeaf => true
  | TLin _ t' => shapes_ok t' s
  | TCase tl tr => (shape_eqb s s && shapes_ok tl s && shapes_ok tr s)%bool
  | TVia sk tjs tarms => (shapes_ok tjs sk && shapes_ok tarms s)%bool
  end.

Definition leaves_ok (t : ctree) (s : shape) (f : nat) (lc : option loopctx) (cs : acs) (p : plan) : Prop :=
  Forall (fun q => leaf_ok (fst q) (snd q) f lc cs p = true) (leaves t s).

Lemma leaves_nonempty : forall t s, leaves t s <> [].
Proof.
  induction t as [| n t IH | tl IHl tr IHr | sk tjs IHj tarms IHa]; intros s; cbn [leaves].
  - discriminate.
  - destruct (leaves t s) eqn:E; [exfalso; exact (IH s E) | discriminate].
  - destruct (leaves tl s) eqn:E; [exfalso; exact (IHl s E) | discriminate].
  - destruct (leaves tjs sk) eqn:E; [exfalso; exact (IHj sk E) | discriminate].
Qed.

Lemma forall_map_cons : forall (P : list navstep * shape -> Prop) x l,
  Forall P (map (fun q => (x :: fst q, snd q)) l) -> Forall (fun q => P (x :: fst q, snd q)) l.
Proof.
  intros P x l H. induction l as [|a l IH]; [constructor|].
  cbn [map] in H. inversion H; subst. constructor; [exact H2 | exact (IH H3)].
Qed.

Lemma some_leaf : forall (P : list navstep * shape -> Prop) l, l <> [] -> Forall P l -> exists q, P q.
Proof. intros P l Hne H. destruct l as [|q l]; [contradiction|]. inversion H; subst. exists q. exact H2. Qed.

Ltac nav_kill H := cbv beta iota in H; discriminate H.

(** Every leaf after the first step [x] of a subtree, seen from the next node. *)
Lemma leaves_step : forall x (l : list (list navstep * shape)) f lc cs p f' lc' cs' p',
  (forall r, nav (x :: r) f lc cs p = nav r f' lc' cs' p') ->
  Forall (fun q => leaf_ok (x :: fst q) (snd q) f lc cs p = true) l ->
  Forall (fun q => leaf_ok (fst q) (snd q) f' lc' cs' p' = true) l.
Proof.
  intros x l f lc cs p f' lc' cs' p' Hnav H. revert H. apply Forall_impl. intros q Hq.
  unfold leaf_ok in Hq |- *. rewrite Hnav in Hq. exact Hq.
Qed.

Theorem tree_cert : forall t s f lc cs p,
  shapes_ok t s = true -> leaves_ok t s f lc cs p -> chk f lc cs p = COk s.
Proof.
  induction t as [| n t IH | tl IHl tr IHr | sk tjs IHj tarms IHa]; intros s f lc cs p Hs H;
    unfold leaves_ok in H; cbn [leaves shapes_ok] in H, Hs.
  - (* a leaf *)
    inversion H as [|q l Hq _]; subst. unfold leaf_ok in Hq. cbn [nav fst snd] in Hq.
    destruct (chk f lc cs p) as [s'|] eqn:E; [|discriminate Hq].
    rewrite (APS.shape_eqb_eq s' s Hq). reflexivity.
  - (* n linear steps *)
    apply forall_map_cons in H.
    destruct (some_leaf _ _ (leaves_nonempty t s) H) as [q Hq].
    unfold leaf_ok in Hq. cbn [nav fst snd] in Hq.
    destruct (Nat.leb n f) eqn:Hn; [|rewrite ?Hn in Hq; nav_kill Hq].
    destruct (lrun n lc cs p) as [[c k]|] eqn:E; [|rewrite ?Hn, ?E in Hq; nav_kill Hq].
    pose proof (proj1 (Nat.leb_le n f) Hn) as Hle.
    replace f with (n + (f - n))%nat by (rewrite Nat.add_comm, Nat.sub_add; [reflexivity | exact Hle]).
    rewrite (lrun_check n (f - n)%nat lc cs p c k E).
    apply (IH s (f - n)%nat lc c k Hs).
    refine (leaves_step (NLin n) _ f lc cs p (f - n)%nat lc c k _ H).
    intros r. cbn [nav]. rewrite Hn, E. reflexivity.
  - (* a PCase2 node *)
    apply Forall_app in H as [HL HR].
    apply forall_map_cons in HL. apply forall_map_cons in HR.
    apply andb_prop in Hs as [Hs HsR]. apply andb_prop in Hs as [Hss HsL].
    destruct (some_leaf _ _ (leaves_nonempty tl s) HL) as [ql HqL].
    destruct (some_leaf _ _ (leaves_nonempty tr s) HR) as [qr HqR].
    unfold leaf_ok in HqL, HqR. cbn [nav fst snd] in HqL, HqR.
    destruct f as [|f]; [nav_kill HqL|].
    destruct (guard_ok lc cs) eqn:Hg; [|rewrite ?Hg in HqL; nav_kill HqL].
    destruct (c2pick true cs p) as [[c1 k1]|] eqn:E1; [|rewrite ?Hg, ?E1 in HqL; nav_kill HqL].
    destruct (c2pick false cs p) as [[c2 k2]|] eqn:E2; [|rewrite ?Hg, ?E2 in HqR; nav_kill HqR].
    apply (case2_pick f lc cs p c1 k1 c2 k2 s Hg E1 E2); [| | exact Hss].
    + apply (IHl s f lc c1 k1 HsL).
      refine (leaves_step (NCase true) _ (S f) lc cs p f lc c1 k1 _ HL).
      intros r. cbn [nav]. rewrite Hg, E1. reflexivity.
    + apply (IHr s f lc c2 k2 HsR).
      refine (leaves_step (NCase false) _ (S f) lc cs p f lc c2 k2 _ HR).
      intros r. cbn [nav]. rewrite Hg, E2. reflexivity.
  - (* a PVia node *)
    apply Forall_app in H as [HJ HA].
    apply forall_map_cons in HJ. apply forall_map_cons in HA.
    apply andb_prop in Hs as [HsJ HsA].
    destruct (some_leaf _ _ (leaves_nonempty tjs sk) HJ) as [qj HqJ].
    unfold leaf_ok in HqJ. cbn [nav fst snd] in HqJ.
    destruct f as [|f]; [nav_kill HqJ|].
    destruct (guard_ok lc cs) eqn:Hg; [|rewrite ?Hg in HqJ; nav_kill HqJ].
    destruct (via_parts p) as [[[[[j js] lo] karms] k]|] eqn:EP; [|rewrite ?Hg, ?EP in HqJ; nav_kill HqJ].
    destruct (via_ok nx0 cs js lo) eqn:Hv; [|rewrite ?Hg, ?EP, ?Hv in HqJ; nav_kill HqJ].
    rewrite (via_parts_some p j js lo karms k EP).
    apply (via_split f lc cs j js lo karms k sk s Hg Hv).
    + apply (IHj sk f lc js k HsJ).
      refine (leaves_step NViaJs _ (S f) lc cs p f lc js k _ HJ).
      intros r. cbn [nav]. rewrite Hg, EP, Hv. reflexivity.
    + apply (IHa s f _ cs karms HsA).
      refine (leaves_step (NViaArms sk) _ (S f) lc cs p f _ cs karms _ HA).
      intros r. cbn [nav]. rewrite Hg, EP, Hv. reflexivity.
Qed.

End Split.

(** The leaf test with [check_fast2] in place of [check] (AsanPlanFast2.v proves
    the two equal): what a part file computes. *)
Definition leaf_ok_fast :=
  ltac:(let t := eval cbv delta [leaf_ok nav lrun lstep] in leaf_ok in
        let t := AsanPlanFast.APF.swap1 t check AsanPlanFast2.APF2.check_fast2 in exact t).

Lemma leaf_ok_fast_eqc : leaf_ok_fast = leaf_ok.
Proof. unfold leaf_ok_fast. rewrite AsanPlanFast2.APF2.check_fast2_eqc. reflexivity. Qed.

Lemma leaf_ok_transfer : forall segs IT A nx0 LIMIT XN XE XB HS KC bfuel ps s f lc cs p,
  leaf_ok_fast segs IT A nx0 LIMIT XN XE XB HS KC bfuel ps s f lc cs p = true ->
  leaf_ok segs IT A nx0 LIMIT XN XE XB HS KC bfuel ps s f lc cs p = true.
Proof. intros segs IT A nx0 LIMIT XN XE XB HS KC bfuel ps s f lc cs p H. rewrite <- leaf_ok_fast_eqc. exact H. Qed.
