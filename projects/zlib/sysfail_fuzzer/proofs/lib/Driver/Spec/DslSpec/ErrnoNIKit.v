(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState ZHookAgreeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNI.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
 
 
Inductive teqR {node R1 R2 : Type} (P : R1 -> R2 -> Prop) : ITree.itree node R1 -> ITree.itree node R2 -> Prop :=
| teqR_ret : forall (r1 : R1) (r2 : R2), P r1 r2 -> teqR P (ITree.Ret r1) (ITree.Ret r2)
| teqR_vis : forall (n : node) (k : ITree.resp -> ITree.itree node R1) (k' : ITree.resp -> ITree.itree node R2),
    (forall rsp, teqR P (k rsp) (k' rsp)) -> teqR P (ITree.Vis n k) (ITree.Vis n k').

Lemma teqR_mono : forall {node R1 R2 : Type} (P P' : R1 -> R2 -> Prop) (t1 : ITree.itree node R1) (t2 : ITree.itree node R2),
  teqR P t1 t2 -> (forall a b, P a b -> P' a b) -> teqR P' t1 t2.
Proof. intros node R1 R2 P P' t1 t2 H HP. induction H; constructor; auto. Qed.

Lemma teqR_refl : forall {node R : Type} (P : R -> R -> Prop) (t : ITree.itree node R), (forall r, P r r) -> teqR P t t.
Proof. intros node R P t HP. induction t; constructor; auto. Qed.

Lemma teqR_bind : forall {node A1 A2 B1 B2 : Type} (P : A1 -> A2 -> Prop) (Q : B1 -> B2 -> Prop)
    (t1 : ITree.itree node A1) (t2 : ITree.itree node A2) (f1 : A1 -> ITree.itree node B1) (f2 : A2 -> ITree.itree node B2),
  teqR P t1 t2 -> (forall a b, P a b -> teqR Q (f1 a) (f2 b)) -> teqR Q (ITree.bind _ t1 f1) (ITree.bind _ t2 f2).
Proof. intros node A1 A2 B1 B2 P Q t1 t2 f1 f2 H Hf. induction H; cbn; [auto| constructor; auto]. Qed.

 
Lemma teqR_eq_teq : forall {node R : Type} (t1 t2 : ITree.itree node R), teqR eq t1 t2 -> ErrnoNI.teq t1 t2.
Proof. intros node R t1 t2 H. induction H as [r1 r2 E|n k k' Hk IH]; [subst; constructor| constructor; exact IH]. Qed.

 
Definition excR {A B : Type} (P : A -> B -> Prop) (x : ITree.Exc.exc A) (y : ITree.Exc.exc B) : Prop :=
  match x, y with
  | ITree.Exc.Unr, ITree.Exc.Unr => True
  | ITree.Exc.Ok a, ITree.Exc.Ok b => P a b
  | _, _ => False
  end.

Lemma excR_mono : forall {A B : Type} (P P' : A -> B -> Prop) x y, excR P x y -> (forall a b, P a b -> P' a b) -> excR P' x y.
Proof. intros A B P P' [|a] [|b] H HP; cbn in *; auto. Qed.

Lemma teqR_ebind : forall {node A1 A2 B1 B2 : Type} (P : A1 -> A2 -> Prop) (Q : B1 -> B2 -> Prop)
    (t1 : ITree.itree node (ITree.Exc.exc A1)) (t2 : ITree.itree node (ITree.Exc.exc A2))
    (f1 : A1 -> ITree.itree node (ITree.Exc.exc B1)) (f2 : A2 -> ITree.itree node (ITree.Exc.exc B2)),
  teqR (excR P) t1 t2 -> (forall a b, P a b -> teqR (excR Q) (f1 a) (f2 b)) ->
  teqR (excR Q) (ITree.ebind t1 f1) (ITree.ebind t2 f2).
Proof.
  intros node A1 A2 B1 B2 P Q t1 t2 f1 f2 H Hf. unfold ITree.ebind. eapply teqR_bind; [exact H|].
  intros [|a] [|b] E; cbn in E; try contradiction; [constructor; exact I| apply Hf; exact E].
Qed.

 
 
 
Definition derr (d1 d2 : DS) : Prop := d2 = sd_t d1 (zt_set_errno (d_t d1) (zt_errno (d_t d2))).
Definition eqe (d1 d2 : DS) : Prop := zt_errno (d_t d1) = zt_errno (d_t d2).
Definition nst (d : DS) : Prop := ~ ErrnoNI.gz_stalled d.
 
Definition slotp (P : DS -> Prop) : Prop := forall d1 d2, d_h d1 = d_h d2 -> P d1 -> P d2.

Lemma errno_rel_iff : forall d1 d2, ErrnoNI.errno_rel d1 d2 <-> derr d1 d2 /\ (eqe d1 d2 \/ nst d1).
Proof. intros d1 d2. unfold ErrnoNI.errno_rel, derr, eqe, nst. tauto. Qed.

Lemma nst_slotp : slotp nst.
Proof. intros d1 d2 E H (i & g & Hg & Hm & Ha). apply H. exists i, g. rewrite E. auto. Qed.

Lemma derr_h : forall d1 d2, derr d1 d2 -> d_h d2 = d_h d1.
Proof. intros d1 d2 ->. reflexivity. Qed.

Lemma derr_refl : forall d, derr d d.
Proof. intros d. destruct d. match goal with t : zt |- _ => destruct t end. reflexivity. Qed.

Lemma derr_eqe_eq : forall d1 d2, derr d1 d2 -> eqe d1 d2 -> d2 = d1.
Proof. intros d1 d2 Hd He. rewrite Hd. unfold eqe in He. rewrite <- He. symmetry. apply derr_refl. Qed.

 
 
 
Inductive tall {node R : Type} (U : R -> Prop) : ITree.itree node R -> Prop :=
| tall_ret : forall r, U r -> tall U (ITree.Ret r)
| tall_vis : forall (n : node) (k : ITree.resp -> ITree.itree node R), (forall rsp, tall U (k rsp)) -> tall U (ITree.Vis n k).

Definition okU {A : Type} (U : A -> Prop) (x : ITree.Exc.exc A) : Prop :=
  match x with ITree.Exc.Unr => True | ITree.Exc.Ok a => U a end.

Lemma tall_true : forall {node A : Type} (t : ITree.itree node (ITree.Exc.exc A)), tall (okU (fun _ => True)) t.
Proof. intros node A t. induction t as [[|a]|n k IH]; constructor; cbn; auto. Qed.

Lemma tall_ebind : forall {node A B : Type} (U : A -> Prop) (V : B -> Prop) (t : ITree.itree node (ITree.Exc.exc A))
    (f : A -> ITree.itree node (ITree.Exc.exc B)),
  tall (okU U) t -> (forall a, U a -> tall (okU V) (f a)) -> tall (okU V) (ITree.ebind t f).
Proof.
  intros node A B U V t f H Hf. unfold ITree.ebind. induction H as [[|a] Ha|n k Hk IH]; cbn.
  - constructor. exact I.
  - apply Hf. exact Ha.
  - constructor. exact IH.
Qed.

Lemma tall_mono : forall {node R : Type} (U U' : R -> Prop) (t : ITree.itree node R), tall U t -> (forall r, U r -> U' r) -> tall U' t.
Proof. intros node R U U' t H HU. induction H; constructor; auto. Qed.

 
Definition md_keeps {A : Type} (K : DS -> DS -> Prop) (c : MDP A) : Prop :=
  forall d s, tall (okU (fun x : A * DS * PState => K d (snd (fst x)))) (c d s).

Lemma md_keeps_ret : forall {A : Type} (K : DS -> DS -> Prop) (a : A), (forall d, K d d) -> md_keeps K (DslMonad.retD a).
Proof. intros A K a HK d s. unfold DslMonad.retD, Monad.mret. constructor. cbn. apply HK. Qed.

Lemma md_keeps_bind : forall {A B : Type} (K : DS -> DS -> Prop) (m : MDP A) (f : A -> MDP B),
  (forall d1 d2 d3, K d1 d2 -> K d2 d3 -> K d1 d3) -> md_keeps K m -> (forall a, md_keeps K (f a)) ->
  md_keeps K (DslMonad.bindD m f).
Proof.
  intros A B K m f HT Hm Hf d s. unfold DslMonad.bindD, Monad.mbind. eapply tall_ebind; [exact (Hm d s)|].
  intros [[a d1] s1] H1. cbn in H1 |- *. eapply tall_mono; [exact (Hf a d1 s1)|]. intros [|[[b d2] s2]]; cbn; [auto|].
  intros H2. exact (HT _ _ _ H1 H2).
Qed.

Lemma md_keeps_liftP : forall {A : Type} (K : DS -> DS -> Prop) (m : Monad.M PState A), (forall d, K d d) -> md_keeps K (DslMonad.liftP m).
Proof.
  intros A K m HK d s. unfold DslMonad.liftP, Monad.mbind, Monad.mret. eapply tall_ebind; [apply tall_true|].
  intros a _. constructor. cbn. apply HK.
Qed.

Lemma md_keeps_modify : forall (K : DS -> DS -> Prop) (f : DS -> DS), (forall d, K d (f d)) -> md_keeps K (DslMonad.modifyD f).
Proof. intros K f HK d s. unfold DslMonad.modifyD, Monad.mret. constructor. cbn. apply HK. Qed.

Lemma md_keeps_get : forall {B : Type} (K : DS -> DS -> Prop) (k : DS -> MDP B),
  (forall d1 d2 d3, K d1 d2 -> K d2 d3 -> K d1 d3) -> (forall d, K d d) -> (forall d, md_keeps K (k d)) ->
  md_keeps K (DslMonad.bindD DslMonad.getD k).
Proof.
  intros B K k HT HR Hk. apply md_keeps_bind; [exact HT| |exact Hk].
  intros d s. unfold DslMonad.getD, Monad.mret. constructor. cbn. apply HR.
Qed.

Lemma md_keeps_unr : forall {A : Type} (K : DS -> DS -> Prop), md_keeps K (@DslMonad.unrD PState bptr zt zobj A).
Proof. intros A K d s. unfold DslMonad.unrD, Monad.munr. constructor. exact I. Qed.

 
Definition keep_ht (d d' : DS) : Prop := d_h d' = d_h d /\ d_t d' = d_t d.

Lemma keep_ht_refl : forall d, keep_ht d d.
Proof. intros d. split; reflexivity. Qed.

Lemma keep_ht_trans : forall d1 d2 d3, keep_ht d1 d2 -> keep_ht d2 d3 -> keep_ht d1 d3.
Proof. intros d1 d2 d3 [H1 T1] [H2 T2]. split; congruence. Qed.

 
Lemma teqR_tall : forall {node A1 A2 : Type} (R : A1 -> A2 -> Prop) (U1 : A1 -> Prop) (U2 : A2 -> Prop)
    (t1 : ITree.itree node (ITree.Exc.exc A1)) (t2 : ITree.itree node (ITree.Exc.exc A2)),
  teqR (excR R) t1 t2 -> tall (okU U1) t1 -> tall (okU U2) t2 -> teqR (excR (fun x y => R x y /\ U1 x /\ U2 y)) t1 t2.
Proof.
  intros node A1 A2 R U1 U2 t1 t2 H. induction H as [r1 r2 Hr|n k k' Hk IH]; intros H1 H2.
  - inversion H1; subst. inversion H2; subst. constructor.
    destruct r1 as [|a]; destruct r2 as [|b]; cbn in *; auto.
  - inversion H1; subst. inversion H2; subst. constructor. intros rsp. apply IH; auto.
Qed.

 
 
 
Definition mdleaf {A B : Type} (RA : A -> B -> Prop) (Q : A -> DS -> Prop) (x : (A * DS) * PState) (y : (B * DS) * PState) : Prop :=
  RA (fst (fst x)) (fst (fst y)) /\ snd x = snd y /\ derr (snd (fst x)) (snd (fst y))
  /\ (eqe (snd (fst x)) (snd (fst y)) \/ Q (fst (fst x)) (snd (fst x))).

Definition md_rel2 {A B : Type} (RA : A -> B -> Prop) (P : DS -> Prop) (Q : A -> DS -> Prop) (c1 : MDP A) (c2 : MDP B) : Prop :=
  forall d1 d2 s, derr d1 d2 -> (eqe d1 d2 \/ P d1) -> teqR (excR (mdleaf RA Q)) (c1 d1 s) (c2 d2 s).

 
Definition md_errno_ok {A : Type} (c : MDP A) : Prop := md_rel2 eq nst (fun _ => nst) c c.

Lemma md_rel2_mono : forall {A B : Type} (RA RA' : A -> B -> Prop) (P P' : DS -> Prop) (Q Q' : A -> DS -> Prop) c1 c2,
  md_rel2 RA P Q c1 c2 -> (forall d, P' d -> P d) -> (forall a b, RA a b -> RA' a b) -> (forall a d, Q a d -> Q' a d) ->
  md_rel2 RA' P' Q' c1 c2.
Proof.
  intros A B RA RA' P P' Q Q' c1 c2 H HP HR HQ d1 d2 s Hd He.
  eapply teqR_mono; [apply H; [exact Hd| destruct He as [E|E]; [left; exact E| right; apply HP; exact E]]|].
  intros x y Hxy. eapply excR_mono; [exact Hxy|]. intros a b (H1 & H2 & H3 & H4). unfold mdleaf.
  split; [apply HR; exact H1|]. split; [exact H2|]. split; [exact H3|]. destruct H4 as [E|E]; [left; exact E| right; apply HQ; exact E].
Qed.

Lemma md_rel2_ret : forall {A B : Type} (RA : A -> B -> Prop) (P : DS -> Prop) (Q : A -> DS -> Prop) (a : A) (b : B),
  RA a b -> (forall d, P d -> Q a d) -> md_rel2 RA P Q (DslMonad.retD a) (DslMonad.retD b).
Proof.
  intros A B RA P Q a b Hab HPQ d1 d2 s Hd He. unfold DslMonad.retD, Monad.mret. constructor. cbn.
  split; [exact Hab|]. split; [reflexivity|]. split; [exact Hd|]. destruct He as [E|E]; [left; exact E| right; apply HPQ; exact E].
Qed.

Lemma md_rel2_bind : forall {A1 A2 B1 B2 : Type} (RA : A1 -> A2 -> Prop) (RB : B1 -> B2 -> Prop) (P : DS -> Prop)
    (Q : A1 -> DS -> Prop) (R : B1 -> DS -> Prop) (m1 : MDP A1) (m2 : MDP A2) (f1 : A1 -> MDP B1) (f2 : A2 -> MDP B2),
  md_rel2 RA P Q m1 m2 -> (forall a b, RA a b -> md_rel2 RB (Q a) R (f1 a) (f2 b)) ->
  md_rel2 RB P R (DslMonad.bindD m1 f1) (DslMonad.bindD m2 f2).
Proof.
  intros A1 A2 B1 B2 RA RB P Q R m1 m2 f1 f2 Hm Hf d1 d2 s Hd He.
  unfold DslMonad.bindD, Monad.mbind. eapply teqR_ebind; [exact (Hm d1 d2 s Hd He)|].
  intros [[a d1'] s1'] [[b d2'] s2'] (Hab & Es & Hd' & He'). cbn in Hab, Es, Hd', He' |- *. subst s2'.
  apply Hf; assumption.
Qed.

Lemma md_rel2_get : forall (P : DS -> Prop), md_rel2 derr P (fun a d => a = d /\ P d) DslMonad.getD DslMonad.getD.
Proof.
  intros P d1 d2 s Hd He. unfold DslMonad.getD, Monad.mret. constructor. cbn.
  split; [exact Hd|]. split; [reflexivity|]. split; [exact Hd|]. destruct He as [E|E]; [left; exact E| right; split; [reflexivity| exact E]].
Qed.

Lemma md_rel2_put : forall (P Q : DS -> Prop) (x1 x2 : DS),
  derr x1 x2 -> (eqe x1 x2 \/ Q x1) -> md_rel2 eq P (fun _ => Q) (DslMonad.putD x1) (DslMonad.putD x2).
Proof.
  intros P Q x1 x2 Hx Hq d1 d2 s Hd He. unfold DslMonad.putD, Monad.mret. constructor. cbn.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Hx| exact Hq].
Qed.

Lemma md_rel2_modify : forall (P Q : DS -> Prop) (f g : DS -> DS),
  (forall d1 d2, derr d1 d2 -> (eqe d1 d2 \/ P d1) -> derr (f d1) (g d2) /\ (eqe (f d1) (g d2) \/ Q (f d1))) ->
  md_rel2 eq P (fun _ => Q) (DslMonad.modifyD f) (DslMonad.modifyD g).
Proof.
  intros P Q f g H d1 d2 s Hd He. unfold DslMonad.modifyD, Monad.mret. constructor. cbn.
  destruct (H d1 d2 Hd He) as [H1 H2]. split; [reflexivity|]. split; [reflexivity|]. split; [exact H1| exact H2].
Qed.

Lemma md_rel2_pure : forall {A B : Type} (RA : A -> B -> Prop) (P : DS -> Prop) (Q : A -> DS -> Prop) (f : DS -> A * DS) (g : DS -> B * DS),
  (forall d1 d2, derr d1 d2 -> (eqe d1 d2 \/ P d1) ->
     RA (fst (f d1)) (fst (g d2)) /\ derr (snd (f d1)) (snd (g d2)) /\ (eqe (snd (f d1)) (snd (g d2)) \/ Q (fst (f d1)) (snd (f d1)))) ->
  md_rel2 RA P Q (DslMonad.pureD f) (DslMonad.pureD g).
Proof.
  intros A B RA P Q f g H d1 d2 s Hd He. unfold DslMonad.pureD, Monad.mret. constructor. cbn.
  destruct (H d1 d2 Hd He) as (H1 & H2 & H3). split; [exact H1|]. split; [reflexivity|]. split; [exact H2| exact H3].
Qed.

Lemma md_rel2_liftP : forall {A : Type} (P : DS -> Prop) (m : Monad.M PState A),
  md_rel2 eq P (fun _ => P) (DslMonad.liftP m) (DslMonad.liftP m).
Proof.
  intros A P m d1 d2 s Hd He. unfold DslMonad.liftP, Monad.mbind, Monad.mret.
  eapply teqR_ebind with (P := eq); [apply teqR_refl; intros [|r]; cbn; auto|].
  intros a b <-. constructor. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hd| exact He].
Qed.

Lemma md_rel2_unr : forall {A B : Type} (RA : A -> B -> Prop) (P : DS -> Prop) (Q : A -> DS -> Prop),
  md_rel2 RA P Q (@DslMonad.unrD PState bptr zt zobj A) (@DslMonad.unrD PState bptr zt zobj B).
Proof. intros A B RA P Q d1 d2 s _ _. unfold DslMonad.unrD, Monad.munr. constructor. exact I. Qed.

Lemma md_errno_ok_bind : forall {A B : Type} (m : MDP A) (f : A -> MDP B),
  md_errno_ok m -> (forall a, md_errno_ok (f a)) -> md_errno_ok (DslMonad.bindD m f).
Proof. intros A B m f Hm Hf. eapply md_rel2_bind; [exact Hm|]. intros a b <-. apply Hf. Qed.

 
Lemma md_errno_ok_iff : forall {A : Type} (c : MDP A),
  md_errno_ok c <->
  (forall d1 d2 s, ErrnoNI.errno_rel d1 d2 ->
     teqR (excR (fun x y => fst (fst x) = fst (fst y) /\ snd x = snd y /\ ErrnoNI.errno_rel (snd (fst x)) (snd (fst y))))
          (c d1 s) (c d2 s)).
Proof.
  intros A c. split.
  - intros H d1 d2 s Hr. apply errno_rel_iff in Hr as [Hd He].
    eapply teqR_mono; [exact (H d1 d2 s Hd He)|]. intros x y Hxy. eapply excR_mono; [exact Hxy|].
    intros a b (H1 & H2 & H3 & H4). split; [exact H1|]. split; [exact H2|]. apply errno_rel_iff. split; [exact H3| exact H4].
  - intros H d1 d2 s Hd He. eapply teqR_mono; [apply H; apply errno_rel_iff; split; [exact Hd| exact He]|].
    intros x y Hxy. eapply excR_mono; [exact Hxy|]. intros a b (H1 & H2 & H3). apply errno_rel_iff in H3 as [H3 H4].
    split; [exact H1|]. split; [exact H2|]. split; [exact H3| exact H4].
Qed.

 
 
 
 
Definition fe (e : Z) (d : DS) : DS := sd_t d (zt_set_errno (d_t d) e).

Lemma derr_fe : forall d e, derr d (fe e d).
Proof. intros d e. reflexivity. Qed.

Lemma derr_inv : forall d1 d2, derr d1 d2 -> d2 = fe (zt_errno (d_t d2)) d1.
Proof. intros d1 d2 H. exact H. Qed.

Lemma eqe_fe : forall d e, zt_errno (d_t (fe e d)) = e.
Proof. intros d e. reflexivity. Qed.

 
Definition pure_blind {A : Type} (f : DS -> A * DS) : Prop :=
  (forall d e, f (fe e d) = (fst (f d), fe e (snd (f d))))
  /\ (forall d, d_h (snd (f d)) = d_h d /\ zt_errno (d_t (snd (f d))) = zt_errno (d_t d)).

Lemma md_rel2_pure_blind : forall {A : Type} (f : DS -> A * DS) (P : DS -> Prop),
  pure_blind f -> slotp P -> md_rel2 eq P (fun _ => P) (DslMonad.pureD f) (DslMonad.pureD f).
Proof.
  intros A f P [Hc Hk] HP. apply md_rel2_pure. intros d1 d2 Hd He. apply derr_inv in Hd. rewrite Hd, Hc. cbn.
  split; [reflexivity|]. split; [apply derr_fe|]. destruct (Hk d1) as [Hh He1]. unfold eqe in *. rewrite eqe_fe.
  destruct He as [E|E]; [left; rewrite He1; exact E| right; eapply HP; [symmetry; exact Hh| exact E]].
Qed.

 
Definition modify_blind (f : DS -> DS) : Prop :=
  (forall d e, f (fe e d) = fe e (f d)) /\ (forall d, d_h (f d) = d_h d /\ zt_errno (d_t (f d)) = zt_errno (d_t d)).

Lemma md_rel2_modify_blind : forall (f : DS -> DS) (P : DS -> Prop),
  modify_blind f -> slotp P -> md_rel2 eq P (fun _ => P) (DslMonad.modifyD f) (DslMonad.modifyD f).
Proof.
  intros f P [Hc Hk] HP. apply md_rel2_modify. intros d1 d2 Hd He. apply derr_inv in Hd. rewrite Hd, Hc.
  split; [apply derr_fe|]. destruct (Hk d1) as [Hh He1]. unfold eqe in *. rewrite eqe_fe.
  destruct He as [E|E]; [left; rewrite He1; exact E| right; eapply HP; [symmetry; exact Hh| exact E]].
Qed.

 
Lemma md_rel2_get_blind : forall {B : Type} (k : DS -> MDP B) (P : DS -> Prop) (R : B -> DS -> Prop),
  (forall d e, k (fe e d) = k d) -> (forall d, md_rel2 eq (fun d' => d' = d /\ P d') R (k d) (k d)) ->
  md_rel2 eq P R (DslMonad.bindD DslMonad.getD k) (DslMonad.bindD DslMonad.getD k).
Proof.
  intros B k P R Hk Hr. eapply md_rel2_bind; [apply md_rel2_get|]. intros a b Hab. apply derr_inv in Hab. rewrite Hab, Hk. eapply md_rel2_mono; [exact (Hr a)| | auto| auto]. intros d (E & Hd). split; [symmetry; exact E| exact Hd].
Qed.

 
 
 
 
Definition gs_rel (g1 g2 : ZHooksS.zgS) : Prop :=
  g2 = ZHooksS.gs_with g1 (ZHooksS.gs_tick g1) (ZHooksS.gs_sys g1) (ZHooksS.gs_errno g2) (ZHooksS.gs_log g1).

 
Definition pm_rel {X : Type} (P : X -> X -> Prop) (x y : Prog.M X) : Prop :=
  match x, y with
  | Prog.MRet a, Prog.MRet b => P a b
  | Prog.MRet _, _ => False
  | _, Prog.MRet _ => False
  | _, _ => True
  end.



Definition sm_errno_ok {A : Type} (garb : Z -> Z -> Z) (Pre : Prop) (Post : A -> Prop)
    (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) : Prop :=
  forall g1 g2, gs_rel g1 g2 -> (ZHooksS.gs_errno g1 = ZHooksS.gs_errno g2 \/ Pre) ->
    pm_rel (fun p q => fst p = fst q /\ gs_rel (snd p) (snd q)
                       /\ (ZHooksS.gs_errno (snd p) = ZHooksS.gs_errno (snd q) \/ Post (fst p)))
           (m (ZHooksS.hooksS garb) g1) (m (ZHooksS.hooksS garb) g2).

 
 
 
Section Lifts.
  Variable dmalloc : Z -> Monad.M PState (option bptr).
  Variable dfree : bptr -> Monad.M PState unit.

   
  Lemma replayD_rel : forall (P : DS -> Prop) (l : list ZHooksD.zev), slotp P ->
    md_rel2 eq P (fun _ => P) (ZHooksD.replayD dmalloc dfree l) (ZHooksD.replayD dmalloc dfree l).
  Proof.
    intros P l HP. induction l as [|ev l IH]; cbn [ZHooksD.replayD].
    - apply md_rel2_ret; auto.
    - destruct ev as [b req|tk|b].
      + eapply md_rel2_bind; [apply md_rel2_liftP|]. intros r r' <-. destruct r as [p|].
        * eapply md_rel2_bind; [apply md_rel2_modify_blind; [| exact HP]|].
          -- split; [intros d e; reflexivity| intros d; split; reflexivity].
          -- intros [] [] _. exact IH.
        * apply md_rel2_unr.
      + exact IH.
      + apply md_rel2_get_blind; [intros d e; reflexivity|]. intros d.
        eapply md_rel2_mono with (P := P) (RA := eq) (Q := fun _ => P); [| intros d' [_ H]; exact H| auto| auto].
        destruct (ZHooksD.blk_lookup b (d_blocks d)) as [[p q]|]; [| exact IH].
        eapply md_rel2_bind; [apply md_rel2_liftP|]. intros [] [] _.
        eapply md_rel2_bind; [apply md_rel2_modify_blind; [| exact HP]|].
        -- split; [intros d0 e; reflexivity| intros d0; split; reflexivity].
        -- intros [] [] _. exact IH.
  Qed.

   
  Lemma zliftD_rel : forall {A : Type} (req garb : Z -> Z -> Z) (m : zhooks ZHooksD.zghost -> SM ZHooksD.zghost A) (P : DS -> Prop),
    slotp P -> md_rel2 eq P (fun _ => P) (ZHooksD.zliftD dmalloc dfree req garb m) (ZHooksD.zliftD dmalloc dfree req garb m).
  Proof.
    intros A req garb m P HP. unfold ZHooksD.zliftD. apply md_rel2_get_blind; [intros d e; reflexivity|]. intros d.
    eapply md_rel2_mono with (P := P) (RA := eq) (Q := fun _ => P); [| intros d' [_ H]; exact H| auto| auto].
    lazymatch goal with |- md_rel2 _ _ _ (match ?t with _ => _ end) _ => destruct t as [[a g]| | |] end;
      try apply md_rel2_unr.
    eapply md_rel2_bind; [apply replayD_rel; exact HP|]. intros [] [] _.
    eapply md_rel2_bind; [apply md_rel2_modify_blind; [| exact HP]|].
    - split; [intros d0 e; reflexivity| intros d0; split; reflexivity].
    - intros [] [] _. apply md_rel2_ret; auto.
  Qed.

   
  Lemma zliftZC_rel : forall {A : Type} (req garb : Z -> Z -> Z) (m : zhooks ZHooksD.zghost -> SM ZHooksD.zghost A) (P : DS -> Prop),
    slotp P -> md_rel2 eq P (fun _ => P) (ZHooksS.zliftZC dmalloc dfree req garb m) (ZHooksS.zliftZC dmalloc dfree req garb m).
  Proof.
    intros A req garb m P HP. unfold ZHooksS.zliftZC. apply md_rel2_get_blind; [intros d e; reflexivity|]. intros d.
    eapply md_rel2_mono with (P := P) (RA := eq) (Q := fun _ => P); [| intros d' [_ H]; exact H| auto| auto].
    lazymatch goal with |- md_rel2 _ _ _ (match ?t with _ => _ end) _ => destruct t as [[a g]| | |] end;
      try apply md_rel2_unr.
    eapply md_rel2_bind; [apply replayD_rel; exact HP|]. intros [] [] _.
    eapply md_rel2_bind; [apply md_rel2_modify_blind; [| exact HP]|].
    - split; [intros d0 e; reflexivity| intros d0; split; reflexivity].
    - intros [] [] _. eapply md_rel2_bind with (RA := eq) (Q := fun _ => P).
      + destruct (ZHooksS.has_deny (ZHooksD.zg_log g)).
        * apply md_rel2_modify. intros d1 d2 Hd He. apply derr_inv in Hd. rewrite Hd.
          split; [reflexivity| left; reflexivity].
        * apply md_rel2_ret; [reflexivity| auto].
      + intros [] [] _. apply md_rel2_ret; auto.
  Qed.

  Lemma gs_rel_gs0 : forall d e, gs_rel (ZHooksS.gs0 d) (ZHooksS.gs0 (fe e d)).
  Proof. intros d e. reflexivity. Qed.

  Lemma gs_rel_eq : forall g1 g2, gs_rel g1 g2 -> ZHooksS.gs_errno g1 = ZHooksS.gs_errno g2 -> g2 = g1.
  Proof. intros [t s c y e l] g2 -> E. cbn in E |- *. subst e. reflexivity. Qed.

   
  Lemma replayD_keeps : forall (l : list ZHooksD.zev), md_keeps keep_ht (ZHooksD.replayD dmalloc dfree l).
  Proof.
    induction l as [|ev l IH]; cbn [ZHooksD.replayD].
    - apply md_keeps_ret. exact keep_ht_refl.
    - destruct ev as [b req|tk|b].
      + apply md_keeps_bind; [exact keep_ht_trans| apply md_keeps_liftP; exact keep_ht_refl|]. intros [p|].
        * apply md_keeps_bind; [exact keep_ht_trans| apply md_keeps_modify; intros d; split; reflexivity| intros _; exact IH].
        * apply md_keeps_unr.
      + exact IH.
      + apply md_keeps_get; [exact keep_ht_trans| exact keep_ht_refl|]. intros d.
        destruct (ZHooksD.blk_lookup b (d_blocks d)) as [[p q]|]; [| exact IH].
        apply md_keeps_bind; [exact keep_ht_trans| apply md_keeps_liftP; exact keep_ht_refl|]. intros _.
        apply md_keeps_bind; [exact keep_ht_trans| apply md_keeps_modify; intros d0; split; reflexivity| intros _; exact IH].
  Qed.

   
  Lemma zliftS_rel : forall {A : Type} (garb : Z -> Z -> Z) (Pre : Prop) (Post : A -> Prop)
      (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) (P : DS -> Prop),
    sm_errno_ok garb Pre Post m -> slotp P -> (forall d, P d -> Pre) ->
    md_rel2 eq P (fun a d => P d /\ Post a) (ZHooksS.zliftS dmalloc dfree garb m) (ZHooksS.zliftS dmalloc dfree garb m).
  Proof.
    intros A garb Pre Post m P Hm HP HPre d1 d2 s Hd He.
    destruct He as [E|E].
    - pose proof (derr_eqe_eq d1 d2 Hd E) as ->. apply teqR_refl. intros [|x]; cbn; [exact I|].
      split; [reflexivity|]. split; [reflexivity|]. split; [apply derr_refl| left; reflexivity].
    - assert (HG : gs_rel (ZHooksS.gs0 d1) (ZHooksS.gs0 d2)) by (apply derr_inv in Hd; rewrite Hd; apply gs_rel_gs0).
      pose proof (Hm _ _ HG (or_intror (HPre d1 E))) as HR.
      unfold ZHooksS.zliftS. cbv beta delta [DslMonad.bindD DslMonad.getD DslMonad.modifyD DslMonad.retD Monad.mbind Monad.mret].
      cbn [ITree.ebind ITree.bind fst snd].
      destruct (m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1)) as [[a1 g1]| | |];
        destruct (m (ZHooksS.hooksS garb) (ZHooksS.gs0 d2)) as [[a2 g2]| | |]; cbn in HR; try contradiction;
        try (unfold DslMonad.unrD, Monad.munr; constructor; exact I).
      destruct HR as (Ea & Hg & Hge). cbn in Ea, Hg, Hge. subst a2.
      assert (HL : ZHooksS.gs_log g2 = ZHooksS.gs_log g1) by (rewrite Hg; reflexivity).
      rewrite HL.
      pose proof (teqR_tall _ _ _ _ _ (replayD_rel P (rev (ZHooksS.gs_log g1)) HP d1 d2 s Hd (or_intror E))
                    (replayD_keeps (rev (ZHooksS.gs_log g1)) d1 s) (replayD_keeps (rev (ZHooksS.gs_log g1)) d2 s)) as HT.
      eapply teqR_ebind; [exact HT|].
      intros [[u1 e1] s1] [[u2 e2] s2] ((_ & Es & Hd1 & _) & (Hh1 & Ht1) & _). cbn in Es, Hd1, Hh1, Ht1 |- *. subst s2.
      apply derr_inv in Hd1. rewrite Hd1. rewrite Hg. cbn.
      constructor. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      destruct Hge as [G|G]; [left; exact G| right; split; [| exact G]].
      eapply HP; [| exact E]. cbn. exact (eq_sym Hh1).
  Qed.
End Lifts.

 
 
 


Definition sm_rel2 {A : Type} (P : Prop) (Q : A -> Prop) (c1 c2 : ZIface.SM ZHooksS.zgS A) : Prop :=
  forall g1 g2, gs_rel g1 g2 -> (ZHooksS.gs_errno g1 = ZHooksS.gs_errno g2 \/ P) ->
    pm_rel (fun p q => fst p = fst q /\ gs_rel (snd p) (snd q)
                       /\ (ZHooksS.gs_errno (snd p) = ZHooksS.gs_errno (snd q) \/ Q (fst p)))
           (c1 g1) (c2 g2).

Lemma sm_errno_ok_rel2 : forall {A : Type} (garb : Z -> Z -> Z) (Pre : Prop) (Post : A -> Prop) m,
  sm_errno_ok garb Pre Post m <-> sm_rel2 Pre Post (m (ZHooksS.hooksS garb)) (m (ZHooksS.hooksS garb)).
Proof. intros A garb Pre Post m. split; intros H; exact H. Qed.

Lemma pm_rel_bind : forall {X Y : Type} (R : X -> X -> Prop) (S : Y -> Y -> Prop) (x y : Prog.M X) (f g : X -> Prog.M Y),
  pm_rel R x y -> (forall a b, R a b -> pm_rel S (f a) (g b)) -> pm_rel S (Prog.mbind x f) (Prog.mbind y g).
Proof. intros X Y R S x y f g H Hf. destruct x, y; cbn in H |- *; try contradiction; auto. Qed.

Lemma gs_rel_inv : forall g1 g2, gs_rel g1 g2 ->
  ZHooksS.gs_tick g2 = ZHooksS.gs_tick g1 /\ ZHooksS.gs_sched32 g2 = ZHooksS.gs_sched32 g1 /\ ZHooksS.gs_cfg g2 = ZHooksS.gs_cfg g1
  /\ ZHooksS.gs_sys g2 = ZHooksS.gs_sys g1 /\ ZHooksS.gs_log g2 = ZHooksS.gs_log g1.
Proof. intros g1 g2 ->. repeat split; reflexivity. Qed.

Lemma sm_rel2_mono : forall {A : Type} (P P' : Prop) (Q Q' : A -> Prop) c1 c2,
  sm_rel2 P Q c1 c2 -> (P' -> P) -> (forall a, Q a -> Q' a) -> sm_rel2 P' Q' c1 c2.
Proof.
  intros A P P' Q Q' c1 c2 H HP HQ g1 g2 Hg He.
  assert (He' : ZHooksS.gs_errno g1 = ZHooksS.gs_errno g2 \/ P) by (destruct He as [E|E]; [left; exact E| right; apply HP; exact E]).
  pose proof (H g1 g2 Hg He') as R. destruct (c1 g1) as [[a g1']| | |], (c2 g2) as [[b g2']| | |]; cbn in R |- *; try contradiction; auto.
  destruct R as (R1 & R2 & R3). split; [exact R1|]. split; [exact R2|]. destruct R3 as [E|E]; [left; exact E| right; apply HQ; exact E].
Qed.

Lemma sm_rel2_ret : forall {A : Type} (P : Prop) (Q : A -> Prop) (a : A), (P -> Q a) -> sm_rel2 P Q (ZIface.sret a) (ZIface.sret a).
Proof.
  intros A P Q a HQ g1 g2 Hg He. unfold ZIface.sret. cbn. split; [reflexivity|]. split; [exact Hg|].
  destruct He as [E|E]; [left; exact E| right; apply HQ; exact E].
Qed.

Lemma sm_rel2_bind : forall {A B : Type} (P : Prop) (Q : A -> Prop) (R : B -> Prop) (m1 m2 : ZIface.SM ZHooksS.zgS A)
    (f1 f2 : A -> ZIface.SM ZHooksS.zgS B),
  sm_rel2 P Q m1 m2 -> (forall a, sm_rel2 (Q a) R (f1 a) (f2 a)) -> sm_rel2 P R (ZIface.sbind m1 f1) (ZIface.sbind m2 f2).
Proof.
  intros A B P Q R m1 m2 f1 f2 Hm Hf g1 g2 Hg He. unfold ZIface.sbind. eapply pm_rel_bind; [exact (Hm g1 g2 Hg He)|].
  intros [a g1'] [b g2'] (Ea & Hg' & He'). cbn in Ea, Hg', He' |- *. subst b. apply Hf; assumption.
Qed.

 
Lemma sm_rel2_gh_errno : forall (garb : Z -> Z -> Z) (Q : Z -> Prop),
  sm_rel2 False Q (ZHooksS.gh_errno (ZHooksS.hooksS garb)) (ZHooksS.gh_errno (ZHooksS.hooksS garb)).
Proof.
  intros garb Q g1 g2 Hg [E|[]]. cbn. split; [exact E|]. split; [exact Hg| left; exact E].
Qed.

 
Lemma sm_rel2_gh_set_errno : forall (garb : Z -> Z -> Z) (P : Prop) (Q : unit -> Prop) (v : Z),
  sm_rel2 P Q (ZHooksS.gh_set_errno (ZHooksS.hooksS garb) v) (ZHooksS.gh_set_errno (ZHooksS.hooksS garb) v).
Proof.
  intros garb P Q v g1 g2 Hg He. pose proof (gs_rel_inv g1 g2 Hg) as (T & SC & CF & SY & L). cbn.
  split; [reflexivity|]. split; [| left; reflexivity]. unfold gs_rel, ZHooksS.gs_with. cbn. rewrite ?T, ?SC, ?CF, ?SY, ?L. reflexivity.
Qed.

 
Lemma sm_rel2_tramp_alloc : forall (garb : Z -> Z -> Z) (P : Prop) (req : Z),
  sm_rel2 P (fun _ => P) (ZHooksS.tramp_alloc req garb) (ZHooksS.tramp_alloc req garb).
Proof.
  intros garb P req g1 g2 Hg He. rewrite Hg. unfold ZHooksS.tramp_alloc, ZHooksS.gs_with. cbn.
  lazymatch goal with |- context [if ?c then _ else _] => destruct c end; cbn.
  - split; [reflexivity|]. split; [reflexivity| left; reflexivity].
  - split; [reflexivity|]. split; [reflexivity|]. destruct He as [E|E]; [left; exact E| right; exact E].
Qed.

Lemma sm_rel2_tramp_free : forall (P : Prop) (b : Prog.blk),
  sm_rel2 P (fun _ => P) (ZHooksS.tramp_free b) (ZHooksS.tramp_free b).
Proof.
  intros P b g1 g2 Hg He. rewrite Hg. unfold ZHooksS.tramp_free, ZHooksS.gs_with. cbn.
  split; [reflexivity|]. split; [reflexivity|]. destruct He as [E|E]; [left; exact E| right; exact E].
Qed.



Definition sys_blind {A : Type} (f : SysState.sysS -> Z -> A * Z * SysState.sysS) : Prop :=
  forall s e1 e2, fst (fst (f s e1)) = fst (fst (f s e2)) /\ snd (f s e1) = snd (f s e2)
    /\ ((snd (fst (f s e1)) = e1 /\ snd (fst (f s e2)) = e2) \/ snd (fst (f s e1)) = snd (fst (f s e2))).

Lemma sm_rel2_sys_step : forall {A : Type} (P : Prop) (f : SysState.sysS -> Z -> A * Z * SysState.sysS),
  sys_blind f -> sm_rel2 P (fun _ => P) (ZHooksS.sys_step f) (ZHooksS.sys_step f).
Proof.
  intros A P f Hf g1 g2 Hg He. pose proof (gs_rel_inv g1 g2 Hg) as (T & SC & CF & SY & L).
  unfold ZHooksS.sys_step. rewrite SY.
  destruct (Hf (ZHooksS.gs_sys g1) (ZHooksS.gs_errno g1) (ZHooksS.gs_errno g2)) as (R1 & R2 & R3).
  destruct (f (ZHooksS.gs_sys g1) (ZHooksS.gs_errno g1)) as [[r1 e1] s1];
    destruct (f (ZHooksS.gs_sys g1) (ZHooksS.gs_errno g2)) as [[r2 e2] s2]; cbn in R1, R2, R3 |- *. subst r2 s2.
  split; [reflexivity|]. split.
  - unfold gs_rel, ZHooksS.gs_with. cbn. rewrite ?T, ?SC, ?CF, ?L. reflexivity.
  - destruct R3 as [(E1 & E2)|E]; [subst e1 e2; exact He| left; exact E].
Qed.

 
Ltac sys_split :=
  repeat (first
    [ match goal with |- context [SysState.tick ?s ?k] => destruct (SysState.tick s k) end
    | match goal with |- context [SysState.open_commit ?s ?f] => destruct (SysState.open_commit s f) end
    | match goal with |- context [SysState.desc_of ?s ?fd] => destruct (SysState.desc_of s fd) end
    | match goal with |- context [if ?c then _ else _] => destruct c end ]; cbn).

Lemma sm_rel2_sys_read : forall (P : Prop) (fd n : Z),
  sm_rel2 P (fun _ => P) (ZHooksS.sys_read_step fd n) (ZHooksS.sys_read_step fd n).
Proof.
  intros P fd n g1 g2 Hg He. pose proof (gs_rel_inv g1 g2 Hg) as (T & SC & CF & SY & L).
  unfold ZHooksS.sys_read_step. rewrite SY. unfold SysState.sys_read. cbn zeta. sys_split;
    (split; [reflexivity|]); (split; [unfold gs_rel, ZHooksS.gs_with; cbn; rewrite ?T, ?SC, ?CF, ?L; reflexivity|]);
    first [left; reflexivity| exact He].
Qed.

Ltac sys_blind_tac :=
  intros ? ? ?; cbn zeta beta; sys_split;
  (split; [reflexivity|]); (split; [reflexivity|]); first [right; reflexivity| left; split; reflexivity].

Lemma sys_blind_open : forall fl, sys_blind (fun s e => SysState.sys_open s e fl).
Proof. intros fl. unfold sys_blind, SysState.sys_open. sys_blind_tac. Qed.
Lemma sys_blind_write : forall fd bs, sys_blind (fun s e => SysState.sys_write s e fd bs (zlength bs) false).
Proof. intros fd bs. unfold sys_blind, SysState.sys_write. sys_blind_tac. Qed.
Lemma sys_blind_lseek : forall fd off wh, sys_blind (fun s e => SysState.sys_lseek s e fd off wh).
Proof. intros fd off wh. unfold sys_blind, SysState.sys_lseek. sys_blind_tac. Qed.
Lemma sys_blind_close : forall fd, sys_blind (fun s e => SysState.sys_close s e fd).
Proof. intros fd. unfold sys_blind, SysState.sys_close. sys_blind_tac. Qed.
Lemma sys_blind_fcntl : forall fd cmd arg, sys_blind (fun s e => SysState.sys_fcntl s e fd cmd arg).
Proof. intros fd cmd arg. unfold sys_blind, SysState.sys_fcntl. sys_blind_tac. Qed.



Lemma zh_fsim_gs : forall (garb : Z -> Z -> Z) (P : Prop),
  ZHookAgreeS.zh_fsim (fun g1 g2 => gs_rel g1 g2 /\ (ZHooksS.gs_errno g1 = ZHooksS.gs_errno g2 \/ P))
    (ZHooksS.gh_z (ZHooksS.hooksS garb)) (ZHooksS.gh_z (ZHooksS.hooksS garb)).
Proof.
  intros garb P. split.
  - intros items size g1 g2 r g1' [Hg He] H. pose proof (sm_rel2_tramp_alloc garb P (ZHooksD.req_zc items size) g1 g2 Hg He) as R.
    cbn [ZIface.zalloc ZIface.zfree ZHooksS.gh_z ZHooksS.hooksS] in H |- *. rewrite H in R. destruct (ZHooksS.tramp_alloc (ZHooksD.req_zc items size) garb g2) as [[r2 g2']| | |]; cbn in R; try contradiction.
    destruct R as (E & R1 & R2). cbn in E, R1, R2. subst r2. exists g2'. split; [reflexivity| split; [exact R1| exact R2]].
  - intros b g1 g2 u g1' [Hg He] H. pose proof (sm_rel2_tramp_free P b g1 g2 Hg He) as R.
    cbn [ZIface.zalloc ZIface.zfree ZHooksS.gh_z ZHooksS.hooksS] in H |- *. rewrite H in R. destruct (ZHooksS.tramp_free b g2) as [[u2 g2']| | |]; cbn in R; try contradiction.
    destruct R as (E & R1 & R2). cbn in E, R1, R2. subst u2. exists g2'. split; [reflexivity| split; [exact R1| exact R2]].
Qed.

 
Lemma sm_rel2_uniform : forall {A : Type} (mz : forall G : Type, zhooks G -> SM G A) (garb : Z -> Z -> Z) (P : Prop),
  ZHookAgreeS.zh_uniform mz ->
  sm_rel2 P (fun _ => P) (mz ZHooksS.zgS (ZHooksS.gh_z (ZHooksS.hooksS garb))) (mz ZHooksS.zgS (ZHooksS.gh_z (ZHooksS.hooksS garb))).
Proof.
  intros A mz garb P U g1 g2 Hg He.
  set (R := fun x y => gs_rel x y /\ (ZHooksS.gs_errno x = ZHooksS.gs_errno y \/ P)).
  set (Ri := fun y x => R x y).
  assert (HFi : ZHookAgreeS.zh_fsim Ri (ZHooksS.gh_z (ZHooksS.hooksS garb)) (ZHooksS.gh_z (ZHooksS.hooksS garb))).
  { split.
    - intros items size y x r y' [Hg' He'] H. pose proof (sm_rel2_tramp_alloc garb P (ZHooksD.req_zc items size) x y Hg' He') as Rr.
      cbn [ZIface.zalloc ZIface.zfree ZHooksS.gh_z ZHooksS.hooksS] in H |- *. rewrite H in Rr. destruct (ZHooksS.tramp_alloc (ZHooksD.req_zc items size) garb x) as [[r1 x']| | |]; cbn in Rr; try contradiction.
      destruct Rr as (E & R1 & R2). cbn in E, R1, R2. subst r1. exists x'. split; [reflexivity| split; [exact R1| exact R2]].
    - intros b y x u y' [Hg' He'] H. pose proof (sm_rel2_tramp_free P b x y Hg' He') as Rr.
      cbn [ZIface.zalloc ZIface.zfree ZHooksS.gh_z ZHooksS.hooksS] in H |- *. rewrite H in Rr. destruct (ZHooksS.tramp_free b x) as [[u1 x']| | |]; cbn in Rr; try contradiction.
      destruct Rr as (E & R1 & R2). cbn in E, R1, R2. subst u1. exists x'. split; [reflexivity| split; [exact R1| exact R2]]. }
  destruct (mz ZHooksS.zgS (ZHooksS.gh_z (ZHooksS.hooksS garb)) g1) as [[a g1']| | |] eqn:E1;
    destruct (mz ZHooksS.zgS (ZHooksS.gh_z (ZHooksS.hooksS garb)) g2) as [[b g2']| | |] eqn:E2; cbn; auto;
    try (destruct (U _ _ R _ _ (zh_fsim_gs garb P) g1 g2 a g1' (conj Hg He) E1) as (g2'' & E2' & _); congruence);
    try (destruct (U _ _ Ri _ _ HFi g2 g1 b g2' (conj Hg He) E2) as (g1'' & E1' & _); congruence).
  destruct (U _ _ R _ _ (zh_fsim_gs garb P) g1 g2 a g1' (conj Hg He) E1) as (g2'' & E2' & [R1 R2]).
  rewrite E2 in E2'. injection E2' as <- <-. split; [reflexivity|]. split; [exact R1| exact R2].
Qed.
