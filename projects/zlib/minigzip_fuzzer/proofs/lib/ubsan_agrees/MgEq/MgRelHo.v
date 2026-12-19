(** * MgEq.MgRelHo — gzio's GzM/MRelH handle invariants and its gzopen walk, for minigzip (       , 2026-11-03;
      S5 P5)

    A copy of gzio's GzM/MRelH (learnings-courier, 2026-10-21; k1t md5 608eb248), lines 26-103 (the handle
    invariants [A0o] / [IOKo] / [INV1] / [INV2] and the frames [HF] / [SF], with their lemmas), 190-251 (the walker
    tactics) and 269-307 (gz_reset's and gz_open's walks with [RKo] and [INV1]: [R_gz_reset_k], [R_gz_open_k]),
    word for word; the gzio harness (dec_plan, its h_ops, fuzz_one_p) is not copied, and the section takes no h_ops.
    [W_gzopen_k] is MRelH's [W_gzopen]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRead GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel MRelU MRelO MRelW MRelL MRelR MRelRA.
Import ListNotations.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* The invariant between calls and the calls' frames                         *)
(* ------------------------------------------------------------------------- *)

(** gzopen's handle (gz_reset): no seek request and no input (lps-gzio-model's A0). *)
Definition A0o {ptr DS IS} (f : option (gzst ptr DS IS)) : Prop :=
  match f with Some g => g_seek g = 0 /\ s_ain (g_strm g) = 0 | None => True end.

(** zlib 1.4 (      , 2026-11-12; after gzio's GzM/MRelH of             's B1, the kit's donor line): ... and next_in
    at the start of [in] (so the write API's invariant holds from the first call on; the size is not negative). *)
Definition B0o {ptr DS IS} (f : option (gzst ptr DS IS)) : Prop :=
  match f with
  | Some g => (g_seek g = 0 /\ s_ain (g_strm g) = 0) /\ in_user g = false /\ soff g = 0 /\ 0 <= g_size g
  | None => True
  end.

(** GzM/MRelWA's IOK (zlib 1.4), on a write handle: next_in points into [in] and the pending input lies in its
    first half ([ins]).  It does not name the error.  (1.3.1: no input pending while next_in points into a caller's
    buffer or past in[0], or the handle in error.) *)
Definition IOKo {ptr DS IS} (f : option (gzst ptr DS IS)) : Prop :=
  match f with
  | Some g => g_mode g = GZ_WRITE -> in_user g = false /\ ins g
  | None => True
  end.

(** The invariants before the first and the second operation. *)
Definition INV1 {ptr DS IS} (f : option (gzst ptr DS IS)) : Prop := RKo f /\ B0o f.
Definition INV2 {ptr DS IS} (f : option (gzst ptr DS IS)) : Prop := RKo f /\ IOKo f.
Arguments INV1 : simpl never.
Arguments INV2 : simpl never.

Lemma B0o_IOKo : forall {ptr DS IS} (f : option (gzst ptr DS IS)), B0o f -> IOKo f.
Proof.
  intros ptr DS IS [g|] A; cbn [B0o IOKo] in *; [|exact I].
  destruct A as [[_ Ea] (Eu & Eo & Hs)]. intros _. split; [exact Eu|]. unfold ins. rewrite Eo, Ea. lia.
Qed.

Lemma rd_IOKo : forall {ptr DS IS} (g : gzst ptr DS IS), g_mode g = GZ_READ -> IOKo (Some g).
Proof. intros ptr DS IS g E W. exfalso. rewrite E in W. unfold GZ_READ, GZ_WRITE in W. lia. Qed.

Lemma B0o_A0o : forall {ptr DS IS} (f : option (gzst ptr DS IS)), B0o f -> A0o f.
Proof. intros ptr DS IS [g|] A; cbn [B0o A0o] in *; [exact (proj1 A) | exact I]. Qed.

(** A write call's frame: the mode kept, and a read handle unchanged. *)
Definition HF {ptr DS IS} (f f' : option (gzst ptr DS IS)) : Prop :=
  match f, f' with
  | Some g, Some g' => g_mode g' = g_mode g /\ (g_mode g = GZ_READ -> g' = g)
  | None, Some _ => False
  | _, None => True
  end.

(** A lib call's frame: the mode kept, and a handle that is not a read handle keeps its stream. *)
Definition SF {ptr DS IS} (f f' : option (gzst ptr DS IS)) : Prop :=
  match f, f' with
  | Some g, Some g' => g_mode g' = g_mode g /\ (g_mode g <> GZ_READ -> g_strm g' = g_strm g)
  | None, Some _ => False
  | _, None => True
  end.

Lemma RKo_HF : forall {ptr DS IS} (f f' : option (gzst ptr DS IS)), RKo f -> HF f f' -> RKo f'.
Proof.
  intros ptr DS IS [g|] [g'|] K H; cbn in *; try exact I; try contradiction.
  destruct H as [Em Ei]. unfold RKm in *. intros Hm. rewrite Em in Hm. rewrite (Ei Hm). exact (K Hm).
Qed.

(** IOK after a lib or a read call as the first operation: a read handle owes none, any other keeps its stream. *)
Lemma IOKo_SF : forall {p1 p2 DS1 DS2 IS1 IS2} (RD : DS1 -> DS2 -> Prop) (RI : IS1 -> IS2 -> Prop)
  (f f' : option (gzst p1 DS1 IS1)) (f2' : option (gzst p2 DS2 IS2)),
  SF f f' -> B0o f -> Ropt (RG RD RI) f' f2' -> IOKo f'.
Proof.
  intros p1 p2 DS1 DS2 IS1 IS2 RD RI [g|] [g'|] f2' H A HR; cbn [SF B0o] in *; try exact I; try contradiction.
  destruct f2' as [g2'|]; cbn [Ropt] in HR; [|contradiction].
  destruct H as [Em Es]. destruct A as [[_ Ea] (Eu & Eo & _)].
  destruct (Z.eq_dec (g_mode g) GZ_READ) as [E|E].
  - apply rd_IOKo. congruence.
  - (* the stream is kept; the size is the result's, not negative by its WF *)
    pose proof (wf_size _ (rg_wf _ _ _ _ HR)) as Hs. specialize (Es E). cbn [IOKo]. intros _.
    unfold ins, in_user, soff in *. rewrite Es. split; [exact Eu | rewrite Eo, Ea; lia].
Qed.

Lemma IOKo_HR : forall {ptr DS IS} (f f' : option (gzst ptr DS IS)), HR f f' -> B0o f -> IOKo f'.
Proof.
  intros ptr DS IS [g|] [g'|] H A; cbn [HR] in *; try exact I; try contradiction.
  destruct H as [Em Ei]. destruct (Z.eq_dec (g_mode g) GZ_READ) as [E|E].
  - apply rd_IOKo. congruence.
  - rewrite (Ei E). exact (B0o_IOKo (Some g) A).
Qed.

Lemma INV1_None : forall {ptr DS IS}, @INV1 ptr DS IS None.
Proof. intros. split; exact I. Qed.
Lemma INV2_None : forall {ptr DS IS}, @INV2 ptr DS IS None.
Proof. intros. split; exact I. Qed.



(* ------------------------------------------------------------------------- *)
(* Tactics                                                                   *)
(* ------------------------------------------------------------------------- *)

(** next_in of gz_reset's result, through its source equation (the handle gz_open built points at the start of [in]). *)
Ltac rsrcH :=
  unfold in_user, soff;
  repeat match goal with H : s_src (g_strm ?a) = _ |- context [s_src (g_strm ?a)] => rewrite H end;
  try gsimp; cbn; first [reflexivity | lia].
Ltac rsizeH :=
  match goal with H : MRel.RG _ _ ?a _ |- 0 <= g_size ?a => exact (proj1 (wf_size _ (rg_wf _ _ _ _ H))) end.

(** [B0o] of gzopen's result: [A0o]'s two parts from gz_reset's post, next_in from its source, the size from WF. *)
Ltac ra0H :=
  lazymatch goal with
  | |- B0o _ =>
      cbn [B0o fst snd];
      first [ exact I
            | (split; [first [assumption | (split; assumption)]
                      | split; [rsrcH | split; [rsrcH | rsizeH]]]) ]
  end.

(** gz_reset keeps the stream's source: through the setters and gz_error's frame. *)
Ltac rsrceqH :=
  lazymatch goal with
  | |- s_src (g_strm _) = s_src (g_strm _) =>
      try gsimp;
      first [ reflexivity | assumption
            | (unfold efr, strm_eq in *; repeat match goal with H : _ /\ _ |- _ => destruct H end;
               repeat match goal with H : _ |- _ => progress gsimp_in H end; gsimp; congruence) ]
  end.

(** gz_reset's [seek = 0]: through the setters after it and gz_error's frame. *)
Ltac rseekH :=
  lazymatch goal with
  | |- g_seek _ = 0 =>
      try gsimp;
      first [ reflexivity | assumption
            | (match goal with H : g_seek ?a = _ |- g_seek ?a = 0 => rewrite H; try gsimp; reflexivity end) ]
  end.

(** [SF] of a result: the mode and the stream by computation or from gz_error's frame; in a read branch the second
    part is void.  Also its two parts, once the walker has unfolded it. *)
Ltac rstrmH :=
  let Hn := fresh "Hn" in intros Hn; gsimp;
  first [ reflexivity | assumption
        | (unfold efr, strm_eq in *; repeat match goal with H : _ /\ _ |- _ => destruct H end; gsimp; congruence)
        | (exfalso; apply Hn; rand; rtests; repeat match goal with H : _ |- _ => progress gsimp_in H end;
           first [ assumption | congruence | (apply not_reading_false; assumption) ]) ].
Ltac rsfH :=
  lazymatch goal with
  | |- SF _ _ => cbn [SF fst snd]; first [ exact I | (split; [rmodeEqA | rstrmH]) ]
  | |- g_mode _ = g_mode _ => rmodeEqA
  | |- g_mode _ <> GZ_READ -> g_strm _ = g_strm _ => rstrmH
  end.

(** [RK] of a state gz_open built (a record literal under setters: size 0, no zlib state, next_in in [in], LOOK). *)
Ltac rkLit :=
  unfold RK, ilen, olen, nodef, infsz, hsz; cbn; repeat split; intros;
  first [ lia | reflexivity | congruence | discriminate | contradiction ].

(** [INV1] of a result: from the hypotheses, or its two parts. *)
Ltac rinvL :=
  lazymatch goal with
  | |- INV1 _ => first [ assumption | (unfold INV1; split; [first [assumption | rkoA] | ra0H]) ]
  end.

(** [RKm] of a handle that is not a read handle (the mode kept from one that is not). *)
Ltac rnotreadH :=
  lazymatch goal with
  | |- RKm _ =>
      unfold RKm; let Hm' := fresh "Hm'" in intros Hm'; exfalso;
      unfold efr, strm_eq in *; repeat match goal with H : _ /\ _ |- _ => destruct H end;
      repeat match goal with H : _ |- _ => progress gsimp_in H end; gsimp;
      first [ congruence | (rtests; congruence) ]
  end.

(** The end of a lib walk. *)
Ltac rfinH := rtests; rmp; cbv beta; cbn [fst snd] in *;
  repeat match goal with |- _ /\ _ => split end;
  first [ rinvL | rsfH | ra0H | rseekH | rsrceqH | rkoA | (unfold RKm; intros ?; rkA) | rnotreadH | rfinR | rfinL ].

(* ------------------------------------------------------------------------- *)

Section Harness.
Context {M1 M2 : Type -> Type} {p1 p2 DS1 DS2 IS1 IS2 : Type}.
Context {ops1 : gz_ops M1 p1 DS1 IS1} {ops2 : gz_ops M2 p2 DS2 IS2}.
Context {RD : DS1 -> DS2 -> Prop} {RI : IS1 -> IS2 -> Prop}.
Context {RM : forall A B, (A -> B -> Prop) -> M1 A -> M2 B -> Prop}.
Arguments RM {A B}.
Variable RH : RelHyps ops1 ops2 RD RI (@RM).

Local Notation G1 := (gzst p1 DS1 IS1).
Local Notation G2 := (gzst p2 DS2 IS2).
Local Notation RG := (RG RD RI).
Local Notation RGo := (RGo RD RI).

Local Ltac rpremH := first [ assumption | rsideA | rkoA | rkA | (unfold RKm; intros ?; rkLit) ].

Local Ltac rcL :=
  let H := rh_of in
  first [ match goal with |- _ (gz_error _ _ ?e _) _ =>
            let Hn := fresh "Hn" in assert (Hn : e <> Z_OK) by rerr_ne;
            eapply (R_gz_error_kne RH); [rsideA | rsideA | rsideA | exact Hn]
          end
        | eapply (R_gz_error_kf RH); rsideA
        | eapply (R_c_open H); rsideA
        (* zlib 1.4 (      , 2026-11-12; S1's "FOR S3" item 2): gz_open sets O_NONBLOCK / FD_CLOEXEC on a caller's fd
           by fcntl (Gz/GzLib); the kit's hypothesis for the call *)
        | apply (rh_fcntl _ _ _ _ _ RH)
        | rcR0 ].

(** gz_reset's gz_error(state, Z_OK, NULL): its frame with the seek request kept. *)
Local Ltac rcLs := first [ eapply (R_gz_error_ks RH); rsideA | rcL ].

Lemma R_gz_reset_k : forall (g1 : G1) (g2 : G2), RG g1 g2 -> RKm g1 ->
  RM (fun h1 h2 => RG h1 h2 /\ RKm h1 /\ g_mode h1 = g_mode g1 /\ s_ain (g_strm h1) = 0 /\ g_seek h1 = 0
                   /\ s_src (g_strm h1) = s_src (g_strm g1))
     (gz_reset ops1 g1) (gz_reset ops2 g2).
Proof.
  intros g1 g2 H K. unfold gz_reset. cbv zeta. gsimp.
  try rewrite <- (rc_mode _ _ (rg_c _ _ _ _ H)).
  destruct (g_mode g1 =? GZ_READ) eqn:Em.
  - apply Z.eqb_eq in Em. pose proof (K Em) as K'. clear K. rwalk rcLs nrm0.
    all: try rfinH.
    all: rdbg.
  - apply Z.eqb_neq in Em. rwalk rcLs nrm0.
    all: try rfinH.
    all: rdbg.
Qed.

Local Ltac rcL2 := first [ eapply R_gz_reset_k; rpremH | rcL ].

Lemma R_gz_open_k : forall path fd mode, open_pathb path = true ->
  RM (fun f1 f2 => RGo f1 f2 /\ INV1 f1) (gz_open ops1 path fd mode) (gz_open ops2 path fd mode).
Proof.
  intros path fd mode Hpo. unfold gz_open. rwalk rcL2 nrm_L.
  all: try rfinH.
  all: rdbg.
Qed.

Lemma W_gzopen_k : forall path mode, open_pathb path = true ->
  RM (fun f1 f2 => RGo f1 f2 /\ INV1 f1) (gzopen ops1 path mode) (gzopen ops2 path mode).
Proof. intros path mode Hpo. apply R_gz_open_k. exact Hpo. Qed.

End Harness.
