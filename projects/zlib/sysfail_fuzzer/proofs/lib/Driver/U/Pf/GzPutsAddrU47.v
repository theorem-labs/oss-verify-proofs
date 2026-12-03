(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzWrite_m GzPut_m.
Import ListNotations.
Open Scope Z_scope.

 
Inductive mrel47 {A B : Type} (R : A -> B -> Prop) : M A -> M B -> Prop :=
| mrel47_ret : forall a b, R a b -> mrel47 R (MRet a) (MRet b)
| mrel47_out : forall bs k1 k2, mrel47 R k1 k2 -> mrel47 R (MOut bs k1) (MOut bs k2)
| mrel47_exit : forall c, mrel47 R (MExit c) (MExit c)
| mrel47_try : forall k1 k2, (forall b, mrel47 R (k1 b) (k2 b)) -> mrel47 R (MTry k1) (MTry k2).

Lemma mrel47_bind : forall {A B C D : Type} (R : A -> B -> Prop) (R' : C -> D -> Prop) m1 m2 f1 f2,
  mrel47 R m1 m2 -> (forall a b, R a b -> mrel47 R' (f1 a) (f2 b)) -> mrel47 R' (mbind m1 f1) (mbind m2 f2).
Proof.
  intros A B C D R R' m1 m2 f1 f2 H. induction H; intros HF; cbn [mbind].
  - apply HF. exact H.
  - constructor. apply IHmrel47. exact HF.
  - constructor.
  - constructor. intros b. apply H0. exact HF.
Qed.

Lemma mrel47_refl : forall {A : Type} (m : M A), mrel47 eq m m.
Proof. intros A m. induction m; constructor; auto. Qed.

Lemma mrel47_mono : forall {A B : Type} (R R' : A -> B -> Prop) m1 m2,
  mrel47 R m1 m2 -> (forall a b, R a b -> R' a b) -> mrel47 R' m1 m2.
Proof. intros A B R R' m1 m2 H HR. induction H; constructor; auto. Qed.

 
Lemma mrel47_eq_cases : forall {A : Type} (m1 m2 : M A), mrel47 eq m1 m2 ->
  (exists x, m1 = MRet x /\ m2 = MRet x) \/ ((forall x, m1 <> MRet x) /\ (forall x, m2 <> MRet x)).
Proof.
  intros A m1 m2 H. destruct H as [a b E| bs k1 k2 _| c| k1 k2 _].
  - left. subst b. exists a. split; reflexivity.
  - right. split; intros x X; discriminate X.
  - right. split; intros x X; discriminate X.
  - right. split; intros x X; discriminate X.
Qed.

 
Definition srel47 {S A B : Type} (R : A -> B -> Prop) (m1 : SM S A) (m2 : SM S B) : Prop :=
  forall s, mrel47 (fun p q => R (fst p) (fst q) /\ snd p = snd q) (m1 s) (m2 s).

Lemma srel47_ret : forall {S A B : Type} (R : A -> B -> Prop) a b, R a b -> @srel47 S A B R (sret a) (sret b).
Proof. intros S A B R a b H s. constructor. split; [exact H| reflexivity]. Qed.

Lemma srel47_bind : forall {S A B C D : Type} (R : A -> B -> Prop) (R' : C -> D -> Prop) (m1 : SM S A) m2 f1 f2,
  srel47 R m1 m2 -> (forall a b, R a b -> srel47 R' (f1 a) (f2 b)) -> srel47 R' (sbind m1 f1) (sbind m2 f2).
Proof.
  intros S A B C D R R' m1 m2 f1 f2 H HF s. unfold sbind.
  apply (mrel47_bind _ _ _ _ _ _ (H s)). intros [a s1] [b s2] [HR HS]. cbv beta iota zeta. cbn [fst snd] in HR, HS. subst s2.
  apply HF. exact HR.
Qed.

Lemma srel47_refl : forall {S A : Type} (m : SM S A), srel47 eq m m.
Proof.
  intros S A m s. apply (mrel47_mono eq); [apply mrel47_refl|]. intros p q <-. split; reflexivity.
Qed.

 
Definition pk47 (p q : gzptr) : Prop :=
  match p, q with GpAt _, GpAt _ => True | GpBuf x, GpBuf y => x = y | _, _ => False end.
Definition gR47 (g1 g2 : gzst) : Prop := g2 = gz_set_next_in (gz_next_in g2) g1 /\ pk47 (gz_next_in g1) (gz_next_in g2).

Lemma gR47_refl : forall g, gR47 g g.
Proof. intros g. split; [destruct g; reflexivity|]. destruct (gz_next_in g); cbn; tauto. Qed.

Lemma gR47_get : forall {T : Type} (f : gzst -> T), (forall g p, f (gz_set_next_in p g) = f g) ->
  forall g1 g2, gR47 g1 g2 -> f g2 = f g1.
Proof. intros T f Hf g1 g2 [E _]. rewrite E. apply Hf. Qed.

Lemma gR47_upd : forall (u : gzst -> gzst), (forall g p, u (gz_set_next_in p g) = gz_set_next_in p (u g)) ->
  (forall g, gz_next_in (u g) = gz_next_in g) -> forall g1 g2, gR47 g1 g2 -> gR47 (u g1) (u g2).
Proof.
  intros u Hu Hn g1 g2 [E P]. split.
  - rewrite E at 1. rewrite Hu. rewrite Hn. rewrite E at 2. reflexivity.
  - rewrite !Hn. exact P.
Qed.

Lemma gR47_nin : forall p1 p2 g1 g2, gR47 g1 g2 -> pk47 p1 p2 -> gR47 (gz_set_next_in p1 g1) (gz_set_next_in p2 g2).
Proof.
  intros p1 p2 g1 g2 [E _] P. split; [| exact P].
  rewrite E. reflexivity.
Qed.

Lemma pk47_add : forall p q k, pk47 p q -> pk47 (GzWrite_m.ptr_add p k) (GzWrite_m.ptr_add q k).
Proof. intros [x|x] [y|y] k P; cbn in *; try tauto. subst. reflexivity. Qed.

Lemma pk47_kind : forall {T : Type} (x y : T) p q, pk47 p q ->
  match q with GpBuf _ => x | GpAt _ => y end = match p with GpBuf _ => x | GpAt _ => y end.
Proof. intros T x y [a|a] [b|b] P; cbn in *; tauto || reflexivity. Qed.

Ltac gsame47 H :=
  rewrite ?(gR47_get gz_self (fun _ _ => eq_refl) _ _ H), ?(gR47_get gz_have (fun _ _ => eq_refl) _ _ H),
    ?(gR47_get gz_next (fun _ _ => eq_refl) _ _ H), ?(gR47_get gz_pos (fun _ _ => eq_refl) _ _ H),
    ?(gR47_get gz_mode (fun _ _ => eq_refl) _ _ H), ?(gR47_get gz_fd (fun _ _ => eq_refl) _ _ H),
    ?(gR47_get gz_path_blk (fun _ _ => eq_refl) _ _ H), ?(gR47_get gz_path (fun _ _ => eq_refl) _ _ H),
    ?(gR47_get gz_size (fun _ _ => eq_refl) _ _ H), ?(gR47_get gz_want (fun _ _ => eq_refl) _ _ H),
    ?(gR47_get gz_in (fun _ _ => eq_refl) _ _ H), ?(gR47_get gz_out (fun _ _ => eq_refl) _ _ H),
    ?(gR47_get gz_direct (fun _ _ => eq_refl) _ _ H), ?(gR47_get gz_junk (fun _ _ => eq_refl) _ _ H),
    ?(gR47_get gz_how (fun _ _ => eq_refl) _ _ H), ?(gR47_get gz_again (fun _ _ => eq_refl) _ _ H),
    ?(gR47_get gz_start (fun _ _ => eq_refl) _ _ H), ?(gR47_get gz_eof (fun _ _ => eq_refl) _ _ H),
    ?(gR47_get gz_past (fun _ _ => eq_refl) _ _ H), ?(gR47_get gz_level (fun _ _ => eq_refl) _ _ H),
    ?(gR47_get gz_strategy (fun _ _ => eq_refl) _ _ H), ?(gR47_get gz_reset (fun _ _ => eq_refl) _ _ H),
    ?(gR47_get gz_finish (fun _ _ => eq_refl) _ _ H), ?(gR47_get gz_skip (fun _ _ => eq_refl) _ _ H),
    ?(gR47_get gz_err (fun _ _ => eq_refl) _ _ H), ?(gR47_get gz_msg (fun _ _ => eq_refl) _ _ H),
    ?(gR47_get gz_avail_in (fun _ _ => eq_refl) _ _ H), ?(gR47_get gz_next_out (fun _ _ => eq_refl) _ _ H),
    ?(gR47_get gz_avail_out (fun _ _ => eq_refl) _ _ H), ?(gR47_get gz_strm (fun _ _ => eq_refl) _ _ H).

 
Ltac gupd47 :=
  repeat match goal with
  | |- gR47 ?a ?a => apply gR47_refl
  | |- gR47 (gz_set_next_in ?p1 ?g1) (gz_set_next_in ?p2 ?g2) =>
      apply gR47_nin; [| try (cbn; first [tauto | reflexivity])]
  | |- gR47 (?u ?g1) (?u ?g2) => apply (gR47_upd u (fun _ _ => eq_refl) (fun _ => eq_refl))
  end.

Lemma in_src47 : forall g1 g2 ext, gR47 g1 g2 -> GzWrite_m.in_src g2 ext = GzWrite_m.in_src g1 ext.
Proof.
  intros g1 g2 ext H. pose proof H as [E P]. unfold GzWrite_m.in_src. gsame47 H.
  destruct (gz_next_in g1), (gz_next_in g2); cbn in P; try tauto. subst. reflexivity.
Qed.

Lemma in_adv47 : forall g1 g2 ext k, gR47 g1 g2 -> exists h1 h2 e,
  GzWrite_m.in_adv g1 ext k = (h1, e) /\ GzWrite_m.in_adv g2 ext k = (h2, e) /\ gR47 h1 h2.
Proof.
  intros g1 g2 ext k H. pose proof H as [E P]. unfold GzWrite_m.in_adv.
  rewrite (pk47_kind ext (GzWrite_m.zskip k ext) _ _ P). gsame47 H.
  do 3 eexists. split; [reflexivity|]. split; [reflexivity|].
  apply (gR47_upd (gz_set_avail_in _) (fun _ _ => eq_refl) (fun _ => eq_refl)).
  apply gR47_nin; [exact H| apply pk47_add; exact P].
Qed.

Lemma defl_step47 : forall g1 g2 ext fl, gR47 g1 g2 -> exists h1 h2 e rc mk,
  GzWrite_m.defl_step g1 ext fl = (h1, e, rc, mk) /\ GzWrite_m.defl_step g2 ext fl = (h2, e, rc, mk) /\ gR47 h1 h2.
Proof.
  intros g1 g2 ext fl H. unfold GzWrite_m.defl_step. rewrite (in_src47 _ _ _ H). gsame47 H.
  destruct (gz_strm g1) as [|z ds|z st].
  - do 5 eexists. split; [reflexivity|]. split; [reflexivity|]. exact H.
  - destruct (DeflateGz.deflate_gm _ ds _ fl) as [ds' zr].
    destruct (in_adv47 g1 g2 ext (zr_consumed zr) H) as (h1 & h2 & e & -> & -> & HR).
    gsame47 HR. do 5 eexists. split; [reflexivity|]. split; [reflexivity|]. gupd47. exact HR.
  - do 5 eexists. split; [reflexivity|]. split; [reflexivity|]. exact H.
Qed.

Lemma reset_strm47 : forall g1 g2, gR47 g1 g2 -> gR47 (GzWrite_m.reset_strm g1) (GzWrite_m.reset_strm g2).
Proof.
  intros g1 g2 H. unfold GzWrite_m.reset_strm. gsame47 H.
  destruct (gz_strm g1) as [|z ds|z st]; [exact H| | exact H].
  destruct (Api14.deflateReset14_m ds _) as [ds' zr]. gupd47. exact H.
Qed.

Definition r2_47 {X : Type} (x y : X * gzst) : Prop := fst x = fst y /\ gR47 (snd x) (snd y).
Definition r3_47 {X : Type} (x y : X * gzst * list Z) : Prop :=
  fst (fst x) = fst (fst y) /\ gR47 (snd (fst x)) (snd (fst y)) /\ snd x = snd y.

 
Lemma gz_error_h47 : forall {G : Type} (hk : ZHooksS.gzhooks G) g1 g2 err msg, gR47 g1 g2 ->
  srel47 gR47 (GzErrorS.gz_error_h hk g1 err msg) (GzErrorS.gz_error_h hk g2 err msg).
Proof.
  intros G hk g1 g2 err msg H. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h, gz_msg_freed, gz_msg_size.
  gsame47 H. apply (srel47_bind eq); [apply srel47_refl|]. intros u u' <-.
  destruct msg as [s|].
  - destruct (err =? Z_MEM_ERROR) eqn:EM.
    + apply srel47_ret. unfold gz_error_m. rewrite EM. gupd47. exact H.
    + apply (srel47_bind eq); [apply srel47_refl|]. intros r r' <-. apply srel47_ret.
      unfold gz_error_m. rewrite EM. gsame47 H. destruct (option_map fst r); gupd47; exact H.
  - apply srel47_ret. unfold gz_error_m. gupd47. exact H.
Qed.

Section Sim47.
  Context {G : Type}.
  Variable hk : ZHooksS.gzhooks G.
  Variable gzerr_m : gzst -> Z -> option (list Z) -> SM G gzst.
  Variable strerror_m : Z -> list Z.
  Hypothesis ERR47 : forall g1 g2 e m, gR47 g1 g2 -> srel47 gR47 (gzerr_m g1 e m) (gzerr_m g2 e m).

  Lemma write0_47 : forall g1 g2 bs, gR47 g1 g2 -> srel47 r2_47 (GzWrite_m.write0 hk g1 bs) (GzWrite_m.write0 hk g2 bs).
  Proof using.
    intros g1 g2 bs H. unfold GzWrite_m.write0. gsame47 H.
    apply (srel47_bind eq); [apply srel47_refl|]. intros u u' <-.
    apply (srel47_bind eq); [apply srel47_refl|]. intros r r' <-.
    apply srel47_ret. split; [reflexivity| cbn [snd]; gupd47; exact H].
  Qed.

  Lemma wr_direct47 : forall f g1 g2 ext, gR47 g1 g2 ->
    srel47 r3_47 (GzWrite_m.wr_direct hk f g1 ext) (GzWrite_m.wr_direct hk f g2 ext).
  Proof using.
    induction f as [|f IH]; intros g1 g2 ext H; cbn [GzWrite_m.wr_direct].
    - apply srel47_ret. split; [reflexivity| split; [exact H| reflexivity]].
    - rewrite (in_src47 _ _ _ H). gsame47 H. destruct (gz_avail_in g1 =? 0).
      + apply srel47_ret. split; [reflexivity| split; [exact H| reflexivity]].
      + apply (srel47_bind r2_47); [apply write0_47; exact H|]. intros [r h1] [r' h2] [Er HR]. cbv beta iota zeta. cbn [fst snd] in Er, HR.
        subst r'. destruct (r <? 0).
        * apply srel47_ret. split; [reflexivity| split; [exact HR| reflexivity]].
        * destruct (in_adv47 h1 h2 ext r HR) as (k1 & k2 & e & -> & -> & KR). apply IH. exact KR.
  Qed.

  Lemma wr_out47 : forall f g1 g2, gR47 g1 g2 ->
    srel47 r2_47 (GzWrite_m.wr_out hk f g1) (GzWrite_m.wr_out hk f g2).
  Proof using.
    induction f as [|f IH]; intros g1 g2 H; cbn [GzWrite_m.wr_out].
    - apply srel47_ret. split; [reflexivity| exact H].
    - gsame47 H. destruct (gz_next g1 <? GzWrite_m.ptr_off (gz_next_out g1)).
      + apply (srel47_bind r2_47); [apply write0_47; exact H|]. intros [r h1] [r' h2] [Er HR]. cbv beta iota zeta. cbn [fst snd] in Er, HR.
        subst r'. gsame47 HR. destruct (r <? 0).
        * apply srel47_ret. split; [reflexivity| exact HR].
        * apply IH. gupd47. exact HR.
      + apply srel47_ret. split; [reflexivity| exact H].
  Qed.

  Lemma dloop47 : forall f g1 g2 ext fl ret, gR47 g1 g2 ->
    srel47 r3_47 (GzWrite_m.dloop hk f g1 ext fl ret) (GzWrite_m.dloop hk f g2 ext fl ret).
  Proof using.
    induction f as [|f IH]; intros g1 g2 ext fl ret H; cbn [GzWrite_m.dloop].
    - apply srel47_ret. split; [reflexivity| split; [exact H| reflexivity]].
    - cbv zeta. gsame47 H.
      apply (srel47_bind r2_47).
      { destruct (_ || _); [apply wr_out47; exact H| apply srel47_ret; split; [reflexivity| exact H]]. }
      intros [ok h1] [ok' h2] [Eo HR]. cbv beta iota zeta. cbn [fst snd] in Eo, HR. subst ok'. destruct (negb ok).
      + apply srel47_ret. split; [reflexivity| split; [exact HR| reflexivity]].
      + gsame47 HR.
        assert (HR' : gR47 (if gz_avail_out h1 =? 0
                             then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size h1) h1)) else h1)
                           (if gz_avail_out h1 =? 0
                             then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size h1) h2)) else h2))
          by (destruct (gz_avail_out h1 =? 0); gupd47; exact HR).
        destruct (defl_step47 _ _ ext fl HR') as (k1 & k2 & e & rc & mk & -> & -> & KR).
        destruct (rc =? GzWrite_m.ZW_STREAM_ERROR); [| destruct (mk =? 0)].
        * apply srel47_ret. split; [reflexivity| split; [exact KR| reflexivity]].
        * apply srel47_ret. split; [reflexivity| split; [exact KR| reflexivity]].
        * apply IH. exact KR.
  Qed.

  Lemma werr47 : forall g1 g2, gR47 g1 g2 ->
    srel47 gR47 (GzWrite_m.werr hk gzerr_m strerror_m g1) (GzWrite_m.werr hk gzerr_m strerror_m g2).
  Proof using ERR47.
    intros g1 g2 H. unfold GzWrite_m.werr.
    apply (srel47_bind eq); [apply srel47_refl|]. intros e e' <-.
    apply ERR47. destruct (e =? GzWrite_m.EAGAIN_W); gupd47; exact H.
  Qed.

  Lemma gz_init_m47 : forall g1 g2, gR47 g1 g2 ->
    srel47 r2_47 (GzWrite_m.gz_init_m hk gzerr_m g1) (GzWrite_m.gz_init_m hk gzerr_m g2).
  Proof using ERR47.
    intros g1 g2 H. unfold GzWrite_m.gz_init_m. gsame47 H.
    apply (srel47_bind eq); [apply srel47_refl|]. intros ri ri' <-.
    destruct ri as [[bi fi]|].
    - destruct (negb (gz_direct g1 =? 0)).
      + apply srel47_ret. split; [reflexivity| cbn [snd]; gupd47; exact H].
      + apply (srel47_bind eq); [apply srel47_refl|]. intros ro ro' <-.
        destruct ro as [[bo fo]|].
        * apply (srel47_bind eq); [apply srel47_refl|]. intros rd rd' <-. destruct rd as [od zr].
          destruct od as [ds|]; [destruct (zr_rc zr =? Z_OK)|].
          -- apply srel47_ret. split; [reflexivity| cbn [snd]; gupd47; exact H].
          -- apply (srel47_bind eq); [apply srel47_refl|]. intros u u' <-.
             apply (srel47_bind eq); [apply srel47_refl|]. intros v v' <-.
             apply (srel47_bind gR47); [apply ERR47; exact H|]. intros h1 h2 HR.
             apply srel47_ret. split; [reflexivity| exact HR].
          -- apply (srel47_bind eq); [apply srel47_refl|]. intros u u' <-.
             apply (srel47_bind eq); [apply srel47_refl|]. intros v v' <-.
             apply (srel47_bind gR47); [apply ERR47; exact H|]. intros h1 h2 HR.
             apply srel47_ret. split; [reflexivity| exact HR].
        * apply (srel47_bind eq); [apply srel47_refl|]. intros u u' <-.
          apply (srel47_bind gR47); [apply ERR47; exact H|]. intros h1 h2 HR.
          apply srel47_ret. split; [reflexivity| exact HR].
    - apply (srel47_bind gR47); [apply ERR47; exact H|]. intros h1 h2 HR.
      apply srel47_ret. split; [reflexivity| exact HR].
  Qed.

  Lemma gz_comp_tail47 : forall g1 g2 ext fl, gR47 g1 g2 ->
    srel47 r3_47 (GzWrite_m.gz_comp_tail hk gzerr_m strerror_m g1 ext fl)
                 (GzWrite_m.gz_comp_tail hk gzerr_m strerror_m g2 ext fl).
  Proof using ERR47.
    intros g1 g2 ext fl H. unfold GzWrite_m.gz_comp_tail. gsame47 H.
    destruct (_ && _ && _).
    - apply srel47_ret. split; [reflexivity| split; [exact H| reflexivity]].
    - assert (H' : gR47 (if gz_reset g1 =? 0 then g1 else gz_set_reset 0 (GzWrite_m.reset_strm g1))
                        (if gz_reset g1 =? 0 then g2 else gz_set_reset 0 (GzWrite_m.reset_strm g2)))
        by (destruct (gz_reset g1 =? 0); [exact H| gupd47; apply reset_strm47; exact H]).
      cbv zeta. rewrite (gR47_get GzWrite_m.dfuel (fun _ _ => eq_refl) _ _ H').
      apply (srel47_bind r3_47); [apply dloop47; exact H'|].
      intros [[co h1] e1] [[co' h2] e2] (Ec & HR & Ee). cbv beta iota zeta. cbn [fst snd] in Ec, HR, Ee. subst co' e2.
      destruct co as [|ret|].
      + apply srel47_ret. split; [reflexivity| split; [| reflexivity]].
        cbn [fst snd]. destruct (fl =? GzWrite_m.ZW_FINISH); gupd47; exact HR.
      + apply (srel47_bind eq); [apply srel47_refl|]. intros e e' <-.
        apply (srel47_bind gR47).
        { apply ERR47. destruct (e =? GzWrite_m.EAGAIN_W), (fl =? GzWrite_m.ZW_FINISH);
            try destruct (ret =? GzWrite_m.ZW_STREAM_END); gupd47; exact HR. }
        intros k1 k2 KR. apply srel47_ret. split; [reflexivity| split; [exact KR| reflexivity]].
      + apply (srel47_bind gR47); [apply ERR47; exact HR|]. intros k1 k2 KR.
        apply srel47_ret. split; [reflexivity| split; [exact KR| reflexivity]].
  Qed.

  Lemma gz_comp_x47 : forall g1 g2 ext fl, gR47 g1 g2 ->
    srel47 r3_47 (GzWrite_m.gz_comp_x hk gzerr_m strerror_m g1 ext fl)
                 (GzWrite_m.gz_comp_x hk gzerr_m strerror_m g2 ext fl).
  Proof using ERR47.
    intros g1 g2 ext fl H. unfold GzWrite_m.gz_comp_x. cbv zeta. gsame47 H.
    apply (srel47_bind r2_47).
    { destruct (gz_size g1 =? 0); [apply gz_init_m47; exact H| apply srel47_ret; split; [reflexivity| exact H]]. }
    intros [r0 h1] [r0' h2] [Er HR]. cbv beta iota zeta. cbn [fst snd] in Er, HR. subst r0'. gsame47 HR.
    destruct (r0 =? -1).
    { apply srel47_ret. split; [reflexivity| split; [exact HR| reflexivity]]. }
    destruct (negb (gz_direct h1 =? 0)).
    { apply (srel47_bind r3_47); [apply wr_direct47; exact HR|].
      intros [[ok k1] e1] [[ok' k2] e2] (Eo & KR & Ee). cbv beta iota zeta. cbn [fst snd] in Eo, KR, Ee. subst ok' e2.
      destruct ok.
      - apply srel47_ret. split; [reflexivity| split; [exact KR| reflexivity]].
      - apply (srel47_bind gR47); [apply werr47; exact KR|]. intros j1 j2 JR.
        apply srel47_ret. split; [reflexivity| split; [exact JR| reflexivity]]. }
    destruct (gz_finish h1 =? 0); [apply gz_comp_tail47; exact HR|].
    cbv zeta.
    change (gz_avail_in (gz_set_finish 0 h1)) with (gz_avail_in h1).
    change (gz_avail_in (gz_set_finish 0 h2)) with (gz_avail_in h2). gsame47 HR.
    destruct (_ && _); [apply gz_comp_tail47; gupd47; exact HR|].
    apply (srel47_bind r3_47); [apply gz_comp_tail47; gupd47; exact HR|].
    intros [[r1 k1] e1] [[r1' k2] e2] (Er1 & KR & _). cbv beta iota zeta. cbn [fst snd] in Er1, KR. subst r1'.
    destruct (r1 =? -1).
    - apply srel47_ret. split; [reflexivity| split; [| reflexivity]]. cbn [fst snd]. gupd47. exact KR.
    - apply gz_comp_tail47. gupd47. exact KR.
  Qed.

   
  Lemma wdir_loop47 : forall f g1 g2 src len put, gR47 g1 g2 ->
    srel47 eq (GzWrite_m.wdir_loop hk gzerr_m strerror_m f g1 src len put)
              (GzWrite_m.wdir_loop hk gzerr_m strerror_m f g2 src len put).
  Proof using ERR47.
    induction f as [|f IH]; intros g1 g2 src len put H; cbn [GzWrite_m.wdir_loop].
    - apply srel47_ret. pose proof H as [E _]. rewrite E. reflexivity.
    - cbv zeta. apply (srel47_bind r3_47); [apply gz_comp_x47; gupd47; exact H|].
      intros [[r h1] s1] [[r' h2] s2] (Er & HR & Es). cbv beta iota zeta. cbn [fst snd] in Er, HR, Es. subst r' s2. gsame47 HR.
      pose proof HR as [E _].
      destruct (r =? -1); [| destruct (_ =? 0)].
      + apply srel47_ret. rewrite E. reflexivity.
      + apply srel47_ret. rewrite E. reflexivity.
      + apply IH. gupd47. exact HR.
  Qed.

  Lemma gz_write_m47 : forall g a a' src len,
    srel47 eq (GzWrite_m.gz_write_m hk gzerr_m strerror_m g a src len)
              (GzWrite_m.gz_write_m hk gzerr_m strerror_m g a' src len).
  Proof using ERR47.
    intros g a a' src len. unfold GzWrite_m.gz_write_m.
    destruct (len =? 0); [apply srel47_refl|].
    apply (srel47_bind eq); [apply srel47_refl|]. intros [r0 h] x <-. cbv beta iota.
    destruct (r0 =? -1); [apply srel47_refl|].
    apply (srel47_bind eq); [apply srel47_refl|]. intros [r1 k] y <-. cbv beta iota.
    destruct (r1 =? -1); [apply srel47_refl|].
    destruct (len <? gz_size k); [apply srel47_refl|].
    apply (srel47_bind eq); [apply srel47_refl|]. intros [r2 j] z <-. cbv beta iota.
    destruct (r2 =? -1); [apply srel47_refl|].
    apply wdir_loop47. apply gR47_nin; [apply gR47_refl| exact I].
  Qed.
End Sim47.

 
Theorem gzputs_addr_rel47 : forall (G : Type) (hk : ZHooksS.gzhooks G) g a a' str (s : G),
  mrel47 eq (GzPut_m.gzputs_m hk g a str s) (GzPut_m.gzputs_m hk g a' str s).
Proof.
  intros G hk g a a' str s.
  assert (SR : srel47 eq (GzPut_m.gzputs_m hk g a str) (GzPut_m.gzputs_m hk g a' str)).
  { unfold GzPut_m.gzputs_m.
    destruct (negb (GzPut_m.gz_guard_w g)); [apply srel47_refl|].
    apply (srel47_bind eq); [apply srel47_refl|]. intros h x <-.
    destruct (2147483648 <=? GzWrite_m.zlen str); [apply srel47_refl|].
    apply (srel47_bind eq); [| intros p q <-; apply srel47_refl].
    apply gz_write_m47. intros g1 g2 e m H. apply gz_error_h47. exact H. }
  apply (mrel47_mono _ _ _ _ (SR s)). intros [p1 p2] [q1 q2] [E1 E2]. cbv beta iota zeta. cbn [fst snd] in E1, E2. subst. reflexivity.
Qed.
