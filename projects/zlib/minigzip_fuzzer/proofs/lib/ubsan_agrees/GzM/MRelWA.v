(** * GzM.MRelWA — the related runs of Gz/GzWrite's API (lps-gzio-model, 2026-10-21; E0's SOUND)

    gzfwrite, gzputs, gzputc, gzflush, gzsetparams and gzclose_w over two instances of [gz_ops], from related
    handles to related results.

    zlib 1.4 (B1,             , 2026-11-12).  Each writer first clears the error (gz_error with Z_OK), and a write
    handle is written to again after a stall with its error still set ([again]); so the handle invariant [IOK] no
    longer has an "or in error" arm.  It is now: next_in points into [in], not into a caller's buffer, on every
    exit (1.4's gz_write points it back after its large writes, failed or not).  1.3.1's [ZOK] (pending input starts
    at [in]'s start) is gone: 1.4's writers do not need it (gzprintf vacates the second half itself).  The rows'
    statements keep their text; [IOK] is the notation that changed.  (gzprintf is in GzM/MRelWP.) *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel MRelO MRelW.
Import ListNotations.
Local Open Scope Z_scope.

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

(** minigzip (             S1, 2026-11-12): gzwrite, which minigzip links and the donor edition (gzio's) had
    dropped; MgEq/MgSoundGz reads it.  The 1.3.1 statement's text ([IOK] is the 1.4 notation above), walked as
    gzputs below: the error cleared, the length test, gz_write. *)
Lemma R_gzwrite : forall (f1 : option G1) (f2 : option G2) buf len, RGo RD RI f1 f2 -> IOK f1 ->
  0 <= len <= zlen buf ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ IOK (fst r1) /\ HF f1 (fst r1)) (gzwrite ops1 gfuel f1 buf len) (gzwrite ops2 gfuel f2 buf len).
Proof.
  intros f1 f2 buf len H HI Hl. unfold gzwrite. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, HI.
  - rwriting H HI.
    + rwalk rcA nrm_W; try rfinW; rdone.
    + rwalk rcA nrm_W; try rfinW; rdone.
  - rwalk rcA nrm_W; try rfinW; rdone.
Qed.

Lemma R_gzfwrite : forall buf size nitems (f1 : option G1) (f2 : option G2), RGo RD RI f1 f2 -> IOK f1 ->
  (nitems * size) mod 2 ^ 64 <= zlen buf -> (nitems * size) mod 2 ^ 64 < 2 ^ 31 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ IOK (fst r1) /\ HF f1 (fst r1))
     (gzfwrite ops1 gfuel buf size nitems f1) (gzfwrite ops2 gfuel buf size nitems f2).
Proof.
  intros buf size nitems f1 f2 H HI Hl Hl31. unfold gzfwrite. destruct f1 as [g1|], f2 as [g2|]; try contradiction;
    cbn in H, HI.
  - rwriting H HI.
    + rwalk rcA nrm_W; try rfinW; rdone.
    + pose proof (Z.mod_pos_bound (nitems * size) (2 ^ 64) ltac:(lia)).
      rwalk rcA nrm_W; try rfinW; rdone.
  - rwalk rcA nrm_W; try rfinW; rdone.
Qed.

Lemma R_gzputs : forall (f1 : option G1) (f2 : option G2) s, RGo RD RI f1 f2 -> IOK f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ IOK (fst r1) /\ HF f1 (fst r1)) (gzputs ops1 gfuel f1 s) (gzputs ops2 gfuel f2 s).
Proof.
  intros f1 f2 s H HI. unfold gzputs. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, HI.
  - rwriting H HI.
    + rwalk rcA nrm_W; try rfinW; rdone.
    + pose proof (zlen_nonneg s). rwalk rcA nrm_W; try rfinW; rdone.
  - rwalk rcA nrm_W; try rfinW; rdone.
Qed.

Lemma R_gzputc : forall (f1 : option G1) (f2 : option G2) c, RGo RD RI f1 f2 -> IOK f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ IOK (fst r1) /\ HF f1 (fst r1)) (gzputc ops1 gfuel f1 c) (gzputc ops2 gfuel f2 c).
Proof.
  intros f1 f2 c H HI. unfold gzputc. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, HI.
  - rwriting H HI.
    + rwalk rcA nrm_W; try rfinW; rdone.
    + rwalk rcA nrm_W; try rfinW; rdone.
  - rwalk rcA nrm_W; try rfinW; rdone.
Qed.

(** gzflush: the pending seek, then gz_comp at the caller's flush.  (The premise of the invariant in the post is
    1.3.1's; at 1.4 the invariant holds on every exit.) *)
Lemma R_gzflush : forall (f1 : option G1) (f2 : option G2) flush, RGo RD RI f1 f2 -> IOK f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ ((flush <> Z_FINISH \/ A0 f1) -> IOK (fst r1)) /\ HF f1 (fst r1))
     (gzflush ops1 gfuel f1 flush) (gzflush ops2 gfuel f2 flush).
Proof.
  intros f1 f2 flush H HI. unfold gzflush. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, HI.
  - rwriting H HI.
    + rwalk rcA nrm_W; try rfinW; rdone.
    + rwalk rcA nrm_W; try rfinW; rdone.
  - rwalk rcA nrm_W; try rfinW; rdone.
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
  all: rwalk rcA nrm_W; try rfinW; rdone.
Qed.

(** gzsetparams after the pending seek: the pending input compressed with the old parameters (Z_BLOCK), then
    deflateParams with no input. *)
Lemma R_gzs_tail : forall (g1 : G1) (g2 : G2) level strategy, RG g1 g2 -> g_mode g1 = GZ_WRITE ->
  in_user g1 = false -> ins g1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ IOK (fst r1) /\ match fst r1 with Some h => g_mode h = GZ_WRITE | None => False end)
     (gzs_tail ops1 gfuel g1 level strategy) (gzs_tail ops2 gfuel g2 level strategy).
Proof.
  intros g1 g2 level strategy H Hm Hnu HI. unfold gzs_tail.
  rwalk ltac:(first [rcA | eapply R_gzs_params; rsideW]) nrm_W; try rfinW; rdone.
Qed.

(** gzsetparams: the tests, the pending seek, then its tail. *)
Lemma R_gzsetparams : forall (f1 : option G1) (f2 : option G2) level strategy, RGo RD RI f1 f2 -> IOK f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ IOK (fst r1) /\ HF f1 (fst r1))
     (gzsetparams ops1 gfuel f1 level strategy) (gzsetparams ops2 gfuel f2 level strategy).
Proof.
  intros f1 f2 level strategy H HI. rewrite (gzsetparams_tail ops1), (gzsetparams_tail ops2).
  destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, HI.
  - rwriting H HI.
    + rwalk rcA nrm_W; try rfinW; rdone.
    + rwalk ltac:(first [ rcA
                        | eapply R_gzs_tail; [rsideW | first [req | rarith] | rsz | rsz] ])
        nrm_W; try rfinW; rdone.
  - rwalk rcA nrm_W; try rfinW; rdone.
Qed.

(** gzclose_w: the pending seek, the last member (Z_FINISH), deflateEnd, the frees and the close.  The handle is
    gone, so only the codes are related. *)
Lemma R_gzclose_w : forall (f1 : option G1) (f2 : option G2), RGo RD RI f1 f2 ->
  RM (Ro RG) (gzclose_w ops1 gfuel f1) (gzclose_w ops2 gfuel f2).
Proof.
  intros f1 f2 H. unfold gzclose_w. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H.
  - rwalk ltac:(first [rcA | rc_O]) nrm_W; try rfinW; rdone.
  - rwalk ltac:(first [rcA | rc_O]) nrm_W; try rfinW; rdone.
Qed.

End API.
