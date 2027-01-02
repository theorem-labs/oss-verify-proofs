(** * GzR.PFetchGM — the model side of gz_fetch's walk on a GZP of any content (HNE-3 R4;        , 2026-11-02)

    - [pfm_look] / [pfm_copy] / [pfm_gzip]: one round of [GzRead.gz_fetch_loop] by [how], and [pfm_cont] its loop
      test ([gft_cont]);
    - [pfm_gzerr_have]: gz_error with a fatal error does not read [x.have] (it clears it), so the call C makes with
      gz_load's count in x.have refines the model's call on the handle as it was;
    - [pfm_gzerr_leaf]: and every result it can give has [x.have = 0] (on [ITreeLeaf.tleaf]);
    - [gerro]: the handle after gz_fetch's read-error arm ([out] holding what was read). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree ITreeLeaf Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** A leaf of [ebind t f] at [Ok r] comes from a leaf [Ok a] of [t] and a leaf [Ok r] of [f a]. *)
Lemma tleaf_ebind : forall {node A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) r,
  tleaf (ebind t f) (Ok r) -> exists a, tleaf t (Ok a) /\ tleaf (f a) (Ok r).
Proof.
  intros node A B t f r. unfold ebind. induction t as [x|n k IH|k IH]; cbn.
  - destruct x as [|a]; cbn; [intros H; discriminate H| intros H; exists a; split; [reflexivity| exact H]].
  - intros (rsp & H). destruct (IH rsp H) as (a & H1 & H2). exists a. split; [exists rsp; exact H1| exact H2].
  - intros (bs & H). destruct (IH bs H) as (a & H1 & H2). exists a. split; [exists bs; exact H1| exact H2].
Qed.

Section FetchM.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.

Lemma pfm_gbind : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pfm_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

(** gz_fetch's loop test after a round that did not finish. *)
Definition gft_cont (n : nat) (g1 : G) : @M St (G * Z) :=
  if (x_have (g_x g1) =? 0) && ((g_eof g1 =? 0) || negb (s_ain (g_strm g1) =? 0))
  then gz_fetch_loop gops gfuel n g1 else gret gops (g1, 0).

Lemma pfm_cont : forall n (g1 : G) s Q ms,
  (x_have (g_x g1) = 0 -> (g_eof g1 = 0 \/ s_ain (g_strm g1) <> 0) -> implM usegs (gz_fetch_loop gops gfuel n g1) s Q ms) ->
  (x_have (g_x g1) <> 0 \/ (g_eof g1 <> 0 /\ s_ain (g_strm g1) = 0) -> evt usegs (Q (g1, 0) s) ms) ->
  implM usegs (gft_cont n g1) s Q ms.
Proof.
  intros n g1 s Q ms H1 H2. unfold gft_cont.
  destruct (Z.eq_dec (x_have (g_x g1)) 0) as [Eh|Eh].
  - rewrite Eh. cbn [Z.eqb andb].
    destruct (Z.eq_dec (g_eof g1) 0) as [Ee|Ee].
    + rewrite Ee. cbn [Z.eqb orb]. apply H1; [exact Eh| left; exact Ee].
    + replace (g_eof g1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ee). cbn [orb].
      destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [Ea|Ea].
      * rewrite Ea. cbn [Z.eqb negb]. apply pfm_gret. apply H2. right. split; assumption.
      * replace (s_ain (g_strm g1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ea). cbn [negb].
        apply H1; [exact Eh| right; exact Ea].
  - replace (x_have (g_x g1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Eh). cbn [andb].
    apply pfm_gret. apply H2. left. exact Eh.
Qed.

(** A round at how = LOOK: gz_look, then -1 out, 0 with how still LOOK out, otherwise the loop test. *)
Lemma pfm_look : forall n (g : G) s Q ms, g_how g = LOOK ->
  implM usegs (gz_look gops gfuel g) s
    (fun z s' ms' =>
       (snd z = -1 -> evt usegs (Q (fst z, -1) s') ms')
       /\ (snd z <> -1 -> g_how (fst z) = LOOK -> evt usegs (Q (fst z, 0) s') ms')
       /\ (snd z <> -1 -> g_how (fst z) <> LOOK -> implM usegs (gft_cont n (fst z)) s' Q ms')) ms ->
  implM usegs (gz_fetch_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Ehow H. cbn [gz_fetch_loop]. apply pfm_gbind. rewrite Ehow, Z.eqb_refl. cbv beta iota.
  apply pfm_gbind. eapply implM_mono; [exact H|]. intros [ga ra] s' ms' (H1 & H2 & H3).
  cbn [fst snd] in H1, H2, H3. cbv beta iota.
  destruct (Z.eq_dec ra (-1)) as [Er|Er].
  - subst ra. replace (-1 =? -1) with true by reflexivity. cbv beta iota.
    apply pfm_gret. apply evt_done. cbv beta iota. apply pfm_gret. exact (H1 eq_refl).
  - replace (ra =? -1) with false by (symmetry; apply Z.eqb_neq; exact Er). cbv beta iota.
    destruct (Z.eq_dec (g_how ga) LOOK) as [El|El].
    + rewrite El, Z.eqb_refl. cbv beta iota.
      apply pfm_gret. apply evt_done. cbv beta iota. apply pfm_gret. exact (H2 Er El).
    + replace (g_how ga =? LOOK) with false by (symmetry; apply Z.eqb_neq; exact El). cbv beta iota.
      apply pfm_gret. apply evt_done. cbv beta iota. exact (H3 Er El).
Qed.

(** A round at how = COPY: gz_load into [out], then out with -1 or 0. *)
Lemma pfm_copy : forall n (g : G) s Q ms, g_how g = COPY ->
  implM usegs (gz_load gops gfuel g (g_size g * 2)) s
    (fun res s' ms' =>
       (snd res = -1 ->
          (* zlib 1.4 (      , 2026-11-12): gz_load counts into x.have and 1.4's gz_error no longer zeroes it, so
             the -1 exit holds the count too (the model: Gz/GzRead.gz_fetch_loop's COPY arm at 1.4).
             Lead's ruling on S6's ASK F1 (c): the model marks "failed after bytes" [unr], so only a read that
             failed with no byte read has to be walked (the handle term is left as it was) *)
          zlen (snd (fst res)) = 0 ->
          evt usegs (Q (set_have (zlen (snd (fst res)))
                          (set_outb (lput (b_data (g_out (fst (fst res)))) 0 (snd (fst res))) (fst (fst res))), -1) s') ms')
       /\ (snd res <> -1 ->
          evt usegs (Q (set_xnext 0 (set_have (zlen (snd (fst res)))
                                       (set_outb (lput (b_data (g_out (fst (fst res)))) 0 (snd (fst res)))
                                                 (fst (fst res)))), 0) s') ms')) ms ->
  implM usegs (gz_fetch_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Ehow H. cbn [gz_fetch_loop]. apply pfm_gbind.
  replace (g_how g =? LOOK) with false by (rewrite Ehow; reflexivity). rewrite Ehow, Z.eqb_refl. cbv beta iota.
  apply pfm_gbind. eapply implM_mono; [exact H|]. intros [[ga got] ra] s' ms' (H1 & H2).
  cbn [fst snd] in H1, H2. cbv beta iota.
  destruct (Z.eq_dec ra (-1)) as [Er|Er].
  - subst ra. replace (-1 =? -1) with true by reflexivity. cbv beta iota.
    destruct (Z.eq_dec (zlen got) 0) as [Eg|Eg].
    + replace (zlen got =? 0) with true by (symmetry; apply Z.eqb_eq; exact Eg). cbv beta iota.
      apply pfm_gret. apply evt_done. cbv beta iota. apply pfm_gret. exact (H1 eq_refl Eg).
    + (* failed after bytes: the model's [unr] *)
      replace (zlen got =? 0) with false by (symmetry; apply Z.eqb_neq; exact Eg). cbv beta iota.
      rewrite gunr_munr. apply implM_unr.
  - replace (ra =? -1) with false by (symmetry; apply Z.eqb_neq; exact Er). cbv beta iota.
    apply pfm_gret. apply evt_done. cbv beta iota. apply pfm_gret. exact (H2 Er).
Qed.

(** A round at how = GZIP: next_out / avail_out set, gz_decomp to [out], then -1 out or the loop test. *)
Lemma pfm_gzip : forall n (g : G) s Q ms, g_how g = GZIP ->
  implM usegs (gz_decomp gops gfuel (set_nout 0 (set_aout (g_size g * 2) g)) false) s
    (fun res s' ms' =>
       (snd res = -1 -> evt usegs (Q (fst (fst res), -1) s') ms')
       /\ (snd res <> -1 -> implM usegs (gft_cont n (fst (fst res))) s' Q ms')) ms ->
  implM usegs (gz_fetch_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Ehow H. cbn [gz_fetch_loop]. apply pfm_gbind.
  replace (g_how g =? LOOK) with false by (rewrite Ehow; reflexivity).
  replace (g_how g =? COPY) with false by (rewrite Ehow; reflexivity).
  replace (g_how g =? GZIP) with true by (rewrite Ehow; reflexivity).  (* 1.4: the GZIP test is explicit *)
  cbv beta iota zeta.
  apply pfm_gbind. eapply implM_mono; [exact H|]. intros [[gb acc] rb] s' ms' (H1 & H2).
  cbn [fst snd] in H1, H2. cbv beta iota.
  destruct (Z.eq_dec rb (-1)) as [Er|Er].
  - subst rb. replace (-1 =? -1) with true by reflexivity. cbv beta iota.
    apply pfm_gret. apply evt_done. cbv beta iota. apply pfm_gret. exact (H1 eq_refl).
  - replace (rb =? -1) with false by (symmetry; apply Z.eqb_neq; exact Er). cbv beta iota.
    apply pfm_gret. apply evt_done. cbv beta iota. exact (H2 Er).
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_error with a fatal error                                               *)
(* ------------------------------------------------------------------------- *)

(** Two binds whose inner continuations agree up to what the outer one makes of them. *)
Lemma impl_bind2_cong : forall {node A B C} (segs : list Segment) (at_node : node -> machine_state -> Prop)
    (t : itree node A) (h1 h2 : A -> itree node B) (k : B -> itree node C) Q ms,
  impl segs at_node (bind node (bind node t h1) k) Q ms ->
  (forall a ms', impl segs at_node (bind node (h1 a) k) Q ms' -> impl segs at_node (bind node (h2 a) k) Q ms') ->
  impl segs at_node (bind node (bind node t h2) k) Q ms.
Proof.
  intros node A B C segs at_node t h1 h2 k Q ms H Hf. revert ms H.
  induction t as [x|n c IH|c IH]; intros ms H; cbn in *.
  - exact (Hf x ms H).
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. apply IH. apply Hk.
  - destruct H as [bs H]. exists bs. apply IH. exact H.
Qed.

(** zlib 1.4 (s2, 2026-11-12): the lemma [pfm_gzerr_have] that stood here ("gz_error with a fatal error does not read
    x.have") is taken out: it is FALSE at 1.4, where gz_error no longer clears x.have ([GzOps.gz_error]: a fatal
    error keeps [x.have]), so [gz_error (set_have h g)] and [gz_error g] give different handles.  Its one user,
    GzR/PFetchG.v's COPY-arm error path, is re-proved for 1.4 on [RFetchG]'s segments. *)

(** zlib 1.4 (s2, 2026-11-12): the lemma [pfm_gzerr_leaf] that stood here ("every result of gz_error with a fatal
    error has x.have = 0") is taken out for the same reason: FALSE at 1.4 (x.have is kept). *)

End FetchM.

(** The handle after gz_fetch's read-error arm: gz_error's x.have / error / message on [g] with [out] holding [Do]. *)
Definition gerro {ptr DS IS : Type} (g : gzst ptr DS IS) (h e : Z) (mg : option (ptr * list Z)) (Do : list Z)
  : gzst ptr DS IS :=
  set_msg mg (set_err e (set_have h (set_outb Do g))).

Lemma gerro_eq : forall {ptr DS IS : Type} (g : gzst ptr DS IS) got h e mg Do,
  set_outb Do (set_msg mg (set_err e (set_have h (set_have got g)))) = gerro g h e mg Do.
Proof.
  intros ptr DS IS g got h e mg Do. unfold gerro.
  destruct g as [self [xh xn xp] mode fd path size want inb [op od] direct how start eof past level strategy reset skip seek
                 err msg strm].
  reflexivity.
Qed.
