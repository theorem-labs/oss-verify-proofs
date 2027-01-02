(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtPairSimN — A4 r5 (         ,           ;                 ,               ): a ONE-SIDED simulation with
      NO CUT, for the ASan-into-plain inclusion with an ANGELIC plain side. NEW (A4 r4's ZL2.RtPairSim is unchanged;
      the plain-into-ASan clause stays r4's,               's rider       ).

    A4 r4's [rsim] is [hsim] both ways, and [hsim] lets the matched side escape by a [tcut] (a stop at a refused memory
    request). For the inclusion of the ASan traces into the plain ones, the plain side only has to EXHIBIT one run per
    ASan run, so its kernel choices (where the maps go) are the proof's to make. Here:
    - [hsimN R ma mb Q]: [hsim] with NO cut escape: every path of [ma] HAS a path of [mb] with the same events and
      matched leaves, and every exit of [ma] is an exit of [mb];
    - its laws are [hsim]'s, the same proofs without the cut branches, except the silent law [hsimN_silent], where the
      matched side is ANGELIC: SOME silent path of [mb] ends [Ok] in the post (no "every path", no stop);
    - [rsimN R m1 m2 Q := hsimN21 (fl R) m2 m1 (flQ Q)]: ONLY the [m2]-to-[m1] half ([m1] the matched, angelic
      side), with [rsim]'s argument order and laws of [rsim]'s names with an N, so A4's driver re-runs under it by
      renaming. ONE-SIDED on purpose: the angelic side's invariant (for the plain heap, a placement fact) need not
      survive EVERY path of that side, which r4's demonic half would ask of it;
    - [rsimN_ttrace]: every complete trace of [m2] is a complete trace of [m1]. No cut. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.

Local Notation M := Monad.M.

(** a node condition that holds everywhere *)
Lemma tglob_True : forall step {R} (t : itree node R) mo, tglob step (fun _ _ => True) t mo.
Proof.
  intros step R t. induction t as [r|n k IH|k IH]; intros mo; cbn [tglob].
  - exact I.
  - split; [exact I|]. intros rsp mo' evs _. apply IH.
  - intros bs. apply IH.
Qed.

(** ** 1. [hsimN]: one direction, no cut *)

Section HalfN.
Context {Sa Sb : Type}.
Variables (stepa stepb : node -> Model -> resp -> Model -> list event -> Prop).
Variables (exita exitb : node -> Model -> word -> Model -> Prop).
Variables (Phia Phib : node -> Model -> Prop).

Local Notation relh := (Sa -> Model -> Sb -> Model -> Prop).
Local Notation Ga := (tglob stepa Phia).
Local Notation Gb := (tglob stepb Phib).

Definition hsimN {A B} (R : relh) (ma : M Sa A) (mb : M Sb B) (Q : A -> B -> relh) : Prop :=
  forall sa moa sb mob, R sa moa sb mob -> Ga (ma sa) moa -> Gb (mb sb) mob ->
    (forall tr ra moa', tpath stepa (ma sa) moa tr ra moa' ->
       exists rb mob', tpath stepb (mb sb) mob tr rb mob' /\ RES Q ra moa' rb mob')
    /\ (forall tr, texit stepa exita (ma sa) moa tr -> texit stepb exitb (mb sb) mob tr).

Lemma hsimN_conseq {A B} (R R' : relh) (ma : M Sa A) (mb : M Sb B) (Q Q' : A -> B -> relh) :
  hsimN R ma mb Q ->
  (forall sa moa sb mob, R' sa moa sb mob -> R sa moa sb mob) ->
  (forall a b sa moa sb mob, Q a b sa moa sb mob -> Q' a b sa moa sb mob) ->
  hsimN R' ma mb Q'.
Proof.
  intros H HR HQ sa moa sb mob HR' Ga0 Gb0. destruct (H sa moa sb mob (HR _ _ _ _ HR') Ga0 Gb0) as [HP HE].
  split; [|exact HE].
  intros tr ra moa' Hp. destruct (HP tr ra moa' Hp) as (rb & mob' & Hpb & HRes).
  exists rb, mob'. split; [exact Hpb|]. destruct ra as [|[a sa']]; destruct rb as [|[b sb']]; cbn in *; auto.
Qed.

Lemma hsimN_ret {A B} (R : relh) (a : A) (b : B) (Q : A -> B -> relh) :
  (forall sa moa sb mob, R sa moa sb mob -> Q a b sa moa sb mob) -> hsimN R (mret a) (mret b) Q.
Proof.
  intros H sa moa sb mob HR _ _. split.
  - intros tr ra moa' Hp. cbn in Hp. destruct Hp as (<- & -> & ->).
    exists (Ok (b, sb)), mob. split; [cbn; repeat split; reflexivity|]. cbn. apply H. exact HR.
  - intros tr Hx. destruct Hx.
Qed.

Lemma hsimN_munr {A B} (R : relh) (Q : A -> B -> relh) : hsimN R (munr (A:=A)) (munr (A:=B)) Q.
Proof.
  intros sa moa sb mob HR _ _. split.
  - intros tr ra moa' Hp. cbn in Hp. destruct Hp as (<- & -> & ->). exists Unr, mob.
    split; [cbn; repeat split; reflexivity| exact I].
  - intros tr Hx. destruct Hx.
Qed.

Lemma hsimN_false {A B} (ma : M Sa A) (mb : M Sb B) Q : hsimN (fun _ _ _ _ => False) ma mb Q.
Proof. intros sa moa sb mob []. Qed.

Lemma hsimN_bind {A B A' B'} (R : relh) (ma : M Sa A) (mb : M Sb B) (Q1 : A -> B -> relh)
      (ka : A -> M Sa A') (kb : B -> M Sb B') (Q : A' -> B' -> relh) :
  hsimN R ma mb Q1 -> (forall a b, hsimN (Q1 a b) (ka a) (kb b) Q) ->
  hsimN R (mbind ma ka) (mbind mb kb) Q.
Proof.
  intros H1 H2 sa moa sb mob HR Ga0 Gb0.
  pose proof (tglob_ebind_l stepa Phia _ _ _ Ga0) as Ga1. pose proof (tglob_ebind_l stepb Phib _ _ _ Gb0) as Gb1.
  destruct (H1 sa moa sb mob HR Ga1 Gb1) as [HP1 HE1]. split.
  - intros tr r moa'' Hp. unfold mbind in Hp. apply tpath_ebind in Hp.
    destruct Hp as [[Hp ->]|(tr1 & [a sa'] & mo1 & tr2 & Hp1 & Hp2 & ->)].
    + destruct (HP1 _ _ _ Hp) as (rb & mob' & Hpb & HRes).
      destruct rb as [|[b sb']]; [|destruct HRes].
      exists Unr, mob'. split; [| exact I]. unfold mbind. apply tpath_ebind. left. auto.
    + destruct (HP1 _ _ _ Hp1) as (rb & mob1 & Hpb1 & HRes).
      destruct rb as [|[b sb']]; [destruct HRes|].
      cbn in HRes. cbn [fst snd] in Hp2.
      pose proof (tglob_ebind_r stepa Phia _ _ _ _ _ _ Ga0 Hp1) as Ga2.
      pose proof (tglob_ebind_r stepb Phib _ _ _ _ _ _ Gb0 Hpb1) as Gb2.
      cbn [fst snd] in Ga2, Gb2.
      destruct (H2 a b sa' mo1 sb' mob1 HRes Ga2 Gb2) as [HP2 _].
      destruct (HP2 _ _ _ Hp2) as (rb & mob'' & Hpb2 & HRes2).
      exists rb, mob''. split; [| exact HRes2]. unfold mbind. apply tpath_ebind.
      right. exists tr1, (b, sb'), mob1, tr2. auto.
  - intros tr Hx. unfold mbind in Hx. apply texit_ebind in Hx.
    destruct Hx as [Hx|(tr1 & [a sa'] & mo1 & tr2 & Hp1 & Hx2 & ->)].
    + unfold mbind. apply texit_ebind. left. exact (HE1 _ Hx).
    + destruct (HP1 _ _ _ Hp1) as (rb & mob1 & Hpb1 & HRes).
      destruct rb as [|[b sb']]; [destruct HRes|].
      cbn in HRes. cbn [fst snd] in Hx2.
      pose proof (tglob_ebind_r stepa Phia _ _ _ _ _ _ Ga0 Hp1) as Ga2.
      pose proof (tglob_ebind_r stepb Phib _ _ _ _ _ _ Gb0 Hpb1) as Gb2.
      cbn [fst snd] in Ga2, Gb2.
      destruct (H2 a b sa' mo1 sb' mob1 HRes Ga2 Gb2) as [_ HE2].
      pose proof (HE2 _ Hx2) as Hx2'.
      unfold mbind. apply texit_ebind. right. exists tr1, (b, sb'), mob1, tr2. auto.
Qed.

Lemma hsimN_pure {A B} (R : relh) (phi : Prop) (ma : M Sa A) (mb : M Sb B) Q :
  (phi -> hsimN R ma mb Q) -> hsimN (fun sa moa sb mob => phi /\ R sa moa sb mob) ma mb Q.
Proof. intros H sa moa sb mob [Hphi HR]. exact (H Hphi sa moa sb mob HR). Qed.

Lemma hsimN_exI {A B X} (R : X -> relh) (ma : M Sa A) (mb : M Sb B) Q :
  (forall x, hsimN (R x) ma mb Q) -> hsimN (fun sa moa sb mob => exists x, R x sa moa sb mob) ma mb Q.
Proof. intros H sa moa sb mob [x HR]. exact (H x sa moa sb mob HR). Qed.

Lemma hsimN_pointwise {A B} (R : relh) (ma : M Sa A) (mb : M Sb B) Q :
  (forall sa moa sb mob, R sa moa sb mob ->
     hsimN (fun sa' moa' sb' mob' => sa' = sa /\ moa' = moa /\ sb' = sb /\ mob' = mob) ma mb Q) ->
  hsimN R ma mb Q.
Proof. intros H sa moa sb mob HR. apply (H sa moa sb mob HR). repeat split; reflexivity. Qed.

Lemma hsimN_glob {A B} (R : relh) (ma : M Sa A) (mb : M Sb B) Q :
  hsimN (fun sa moa sb mob => R sa moa sb mob /\ Ga (ma sa) moa /\ Gb (mb sb) mob) ma mb Q -> hsimN R ma mb Q.
Proof. intros H sa moa sb mob HR Ga0 Gb0. apply (H sa moa sb mob); auto. Qed.

Lemma hsimN_get (R : relh) :
  hsimN R mget mget (fun a b sa moa sb mob => a = sa /\ b = sb /\ R sa moa sb mob).
Proof.
  intros sa moa sb mob HR _ _. split; [|intros tr []].
  intros tr ra moa' Hp. cbn in Hp. destruct Hp as (<- & -> & ->).
  exists (Ok (sb, sb)), mob. split; [cbn; repeat split; reflexivity|]. cbn. auto.
Qed.

Lemma hsimN_upd (R : relh) (Q : unit -> unit -> relh) (fa : Sa -> Sa) (fb : Sb -> Sb) :
  (forall sa moa sb mob, R sa moa sb mob -> Q tt tt (fa sa) moa (fb sb) mob) ->
  hsimN R (mupd fa) (mupd fb) Q.
Proof.
  intros H sa moa sb mob HR _ _. split; [|intros tr []].
  intros tr ra moa' Hp. cbn in Hp. destruct Hp as (<- & -> & ->).
  exists (Ok (tt, fb sb)), mob. split; [cbn; repeat split; reflexivity|]. cbn. apply H. exact HR.
Qed.

Lemma hsimN_pick (R : relh) (n : Z) :
  hsimN R (mpick n) (mpick n) (fun a b sa moa sb mob => a = b /\ R sa moa sb mob).
Proof.
  intros sa moa sb mob HR _ _. split.
  - intros tr ra moa' Hp. cbn in Hp. destruct Hp as [bs (<- & -> & ->)].
    exists (Ok (fit n bs, sb)), mob. split; [cbn; exists bs; repeat split|]. cbn. split; [reflexivity| exact HR].
  - intros tr Hx. cbn in Hx. destruct Hx as [bs Hx]. destruct Hx.
Qed.

Lemma hsimN_loop {X Y A B} (I : X -> Y -> relh) (Q : A -> B -> relh)
      (bodya : X -> M Sa (X + A)) (bodyb : Y -> M Sb (Y + B)) :
  (forall x y, hsimN (I x y) (bodya x) (bodyb y)
     (fun r r' sa moa sb mob => match r, r' with
                                | inl x', inl y' => I x' y' sa moa sb mob
                                | inr a, inr b => Q a b sa moa sb mob
                                | _, _ => False
                                end)) ->
  forall fuel x y, hsimN (I x y) (mloop fuel bodya x) (mloop fuel bodyb y) Q.
Proof.
  intros Hb fuel. induction fuel as [|fuel IH]; intros x y; cbn [mloop].
  - apply hsimN_munr.
  - eapply hsimN_bind; [apply Hb|]. intros [x'|a] [y'|b]; cbn beta.
    + apply IH.
    + apply hsimN_false.
    + apply hsimN_false.
    + apply hsimN_ret. auto.
Qed.

(** a silent total computation on the followed side, matched by ONE silent path of the other side (ANGELIC) *)
Lemma hsimN_silent {A B} (R : relh) (ma : M Sa A) (mb : M Sb B) (Q : A -> B -> relh) :
  (forall sa moa sb mob, R sa moa sb mob -> Ga (ma sa) moa -> Gb (mb sb) mob ->
     exists Pa, STOT stepa exita (ma sa) moa Pa
            /\ forall a sa' moa', Pa a sa' moa' ->
                 exists b sb' mob', tpath stepb (mb sb) mob [] (Ok (b, sb')) mob' /\ Q a b sa' moa' sb' mob') ->
  hsimN R ma mb Q.
Proof.
  intros H sa moa sb mob HR Ga0 Gb0.
  destruct (H sa moa sb mob HR Ga0 Gb0) as (Pa & (A1 & A2 & _) & HQ). split.
  - intros tr ra moa' Hp. destruct (A1 _ _ _ Hp) as (-> & a & sa' & -> & HPa).
    destruct (HQ a sa' moa' HPa) as (b & sb' & mob' & Hpb & HQ').
    exists (Ok (b, sb')), mob'. split; [exact Hpb|]. cbn. exact HQ'.
  - intros tr Hx. destruct (A2 _ Hx).
Qed.

Lemma hsimN_node {A B} (na nb : node) (deca : resp -> option A) (decb : resp -> option B) (R : relh)
    (Q : A -> B -> relh) :
  (forall sa moa sb mob, R sa moa sb mob -> Phia na moa -> Phib nb mob ->
     (forall rspa moa' evs, stepa na moa rspa moa' evs ->
        exists rspb mob', stepb nb mob rspb mob' evs /\
          match deca rspa, decb rspb with
          | Some a, Some b => Q a b sa moa' sb mob'
          | None, None => True
          | _, _ => False
          end)
     /\ (forall code moa', exita na moa code moa' ->
        exists mob', exitb nb mob code mob' /\ m_fs mob' = m_fs moa')) ->
  hsimN R (msys na deca) (msys nb decb) Q.
Proof.
  intros H sa moa sb mob HR Ga0 Gb0.
  unfold msys in Ga0, Gb0. unfold enode in Ga0, Gb0. apply tglob_vis in Ga0 as [Pa _].
  apply tglob_vis in Gb0 as [Pb _].
  destruct (H _ _ _ _ HR Pa Pb) as [HS HX]. split.
  - intros tr ra moa' Hp. unfold msys in Hp. apply tpath_enode in Hp. destruct Hp as (rsp & Hst & ->).
    destruct (HS rsp moa' tr Hst) as (rspb & mob' & Hstb & HM).
    exists (match decb rspb with Some b => Ok (b, sb) | None => Unr end), mob'. split.
    + unfold msys. apply tpath_enode. exists rspb. split; [exact Hstb|]. destruct (decb rspb); reflexivity.
    + destruct (deca rsp) as [a|]; destruct (decb rspb) as [b|]; cbn; auto.
  - intros tr Hx. unfold msys in Hx. apply texit_enode in Hx. destruct Hx as (code & moa' & Hex & ->).
    destruct (HX code moa' Hex) as (mob' & Hexb & Efs).
    unfold msys. apply texit_enode. exists code, mob'. rewrite Efs. auto.
Qed.

End HalfN.

(** ** 2. [rsimN]: the [m2]-to-[m1] half of [rsim], no cut, in [rsim]'s argument order *)

Section BothN.
Context {S1 S2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (exit1 exit2 : node -> Model -> word -> Model -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).

Local Notation relS := (rel S1 S2).
Local Notation hsimN21 := (hsimN step2 step1 exit2 exit1 Phi2 Phi1).

Definition rsimN {A B} (R : relS) (m1 : M S1 A) (m2 : M S2 B) (Q : A -> B -> relS) : Prop :=
  hsimN21 (fl R) m2 m1 (flQ Q).

Lemma rsimN_conseq {A B} (R R' : relS) (m1 : M S1 A) (m2 : M S2 B) (Q Q' : A -> B -> relS) :
  rsimN R m1 m2 Q ->
  (forall s1 mo1 s2 mo2, R' s1 mo1 s2 mo2 -> R s1 mo1 s2 mo2) ->
  (forall a b s1 mo1 s2 mo2, Q a b s1 mo1 s2 mo2 -> Q' a b s1 mo1 s2 mo2) ->
  rsimN R' m1 m2 Q'.
Proof.
  intros H HR HQ. eapply hsimN_conseq; [exact H| intros; apply HR; assumption|].
  intros b a s2 mo2 s1 mo1; unfold flQ, fl; apply HQ.
Qed.

Lemma rsimN_pre {A B} (R R' : relS) (m1 : M S1 A) (m2 : M S2 B) (Q : A -> B -> relS) :
  rsimN R m1 m2 Q -> (forall s1 mo1 s2 mo2, R' s1 mo1 s2 mo2 -> R s1 mo1 s2 mo2) -> rsimN R' m1 m2 Q.
Proof. intros H HR. eapply rsimN_conseq; eauto. Qed.

Lemma rsimN_post {A B} (R : relS) (m1 : M S1 A) (m2 : M S2 B) (Q Q' : A -> B -> relS) :
  rsimN R m1 m2 Q -> (forall a b s1 mo1 s2 mo2, Q a b s1 mo1 s2 mo2 -> Q' a b s1 mo1 s2 mo2) -> rsimN R m1 m2 Q'.
Proof. intros H HQ. eapply rsimN_conseq; eauto. Qed.

Lemma rsimN_ret {A B} (R : relS) (a : A) (b : B) (Q : A -> B -> relS) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> Q a b s1 mo1 s2 mo2) -> rsimN R (mret a) (mret b) Q.
Proof. intros H. apply hsimN_ret. intros s2 mo2 s1 mo1; unfold flQ, fl; apply H. Qed.

Lemma rsimN_munr {A B} (R : relS) (Q : A -> B -> relS) : rsimN R (munr (A:=A)) (munr (A:=B)) Q.
Proof. apply hsimN_munr. Qed.

Lemma rsimN_false {A B} (m1 : M S1 A) (m2 : M S2 B) Q : rsimN (fun _ _ _ _ => False) m1 m2 Q.
Proof. intros s2 mo2 s1 mo1 []. Qed.

Lemma rsimN_bind {A B A' B'} (R : relS) (m1 : M S1 A) (m2 : M S2 B) (Q1 : A -> B -> relS)
      (k1 : A -> M S1 A') (k2 : B -> M S2 B') (Q : A' -> B' -> relS) :
  rsimN R m1 m2 Q1 -> (forall a b, rsimN (Q1 a b) (k1 a) (k2 b) Q) ->
  rsimN R (mbind m1 k1) (mbind m2 k2) Q.
Proof. intros H1 H2. eapply hsimN_bind; [exact H1|]. intros b a. exact (H2 a b). Qed.

Lemma rsimN_seq {A B A' B'} (R R1 : relS) (m1 : M S1 A) (m2 : M S2 B)
      (k1 : A -> M S1 A') (k2 : B -> M S2 B') (Q : A' -> B' -> relS) :
  rsimN R m1 m2 (fun _ _ => R1) -> (forall a b, rsimN R1 (k1 a) (k2 b) Q) ->
  rsimN R (mbind m1 k1) (mbind m2 k2) Q.
Proof. intros H1 H2. eapply rsimN_bind; [exact H1|]. intros a b. apply H2. Qed.

Lemma rsimN_pure {A B} (R : relS) (phi : Prop) (m1 : M S1 A) (m2 : M S2 B) Q :
  (phi -> rsimN R m1 m2 Q) -> rsimN (fun s1 mo1 s2 mo2 => phi /\ R s1 mo1 s2 mo2) m1 m2 Q.
Proof. intros H s2 mo2 s1 mo1 [Hphi HR]. exact (H Hphi s2 mo2 s1 mo1 HR). Qed.

Lemma rsimN_bind_eq {A A' B'} (R : relS) (m1 : M S1 A) (m2 : M S2 A) (R1 : A -> relS)
      (k1 : A -> M S1 A') (k2 : A -> M S2 B') (Q : A' -> B' -> relS) :
  rsimN R m1 m2 (fun a b s1 mo1 s2 mo2 => a = b /\ R1 a s1 mo1 s2 mo2) ->
  (forall a, rsimN (R1 a) (k1 a) (k2 a) Q) ->
  rsimN R (mbind m1 k1) (mbind m2 k2) Q.
Proof.
  intros H1 H2. eapply rsimN_bind; [exact H1|]. intros a b.
  apply (rsimN_pure (R1 a) (a = b)). intros <-. apply H2.
Qed.

Lemma rsimN_exI {A B X} (R : X -> relS) (m1 : M S1 A) (m2 : M S2 B) Q :
  (forall x, rsimN (R x) m1 m2 Q) -> rsimN (fun s1 mo1 s2 mo2 => exists x, R x s1 mo1 s2 mo2) m1 m2 Q.
Proof. intros H s2 mo2 s1 mo1 [x HR]. exact (H x s2 mo2 s1 mo1 HR). Qed.

Lemma rsimN_pointwise {A B} (R : relS) (m1 : M S1 A) (m2 : M S2 B) Q :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 ->
     rsimN (fun s1' mo1' s2' mo2' => s1' = s1 /\ mo1' = mo1 /\ s2' = s2 /\ mo2' = mo2) m1 m2 Q) ->
  rsimN R m1 m2 Q.
Proof.
  intros H. apply hsimN_pointwise. intros s2 mo2 s1 mo1 HR.
  eapply hsimN_conseq; [exact (H s1 mo1 s2 mo2 HR)| | intros; assumption].
  intros s2' mo2' s1' mo1' (-> & -> & -> & ->). unfold fl. repeat split; reflexivity.
Qed.

Lemma rsimN_glob {A B} (R : relS) (m1 : M S1 A) (m2 : M S2 B) Q :
  rsimN (fun s1 mo1 s2 mo2 => R s1 mo1 s2 mo2 /\ tglob step1 Phi1 (m1 s1) mo1 /\ tglob step2 Phi2 (m2 s2) mo2)
       m1 m2 Q ->
  rsimN R m1 m2 Q.
Proof.
  intros H. apply hsimN_glob. eapply hsimN_conseq; [exact H| | intros; assumption].
  intros s2 mo2 s1 mo1 (HR & G2 & G1). unfold fl. auto.
Qed.

Lemma rsimN_if {A B} (b : bool) (R : relS) (m1 m1' : M S1 A) (m2 m2' : M S2 B) Q :
  (b = true -> rsimN R m1 m2 Q) -> (b = false -> rsimN R m1' m2' Q) ->
  rsimN R (if b then m1 else m1') (if b then m2 else m2') Q.
Proof. intros H1 H2. destruct b; auto. Qed.

Lemma rsimN_get (R : relS) :
  rsimN R mget mget (fun a b s1 mo1 s2 mo2 => a = s1 /\ b = s2 /\ R s1 mo1 s2 mo2).
Proof.
  eapply hsimN_conseq; [apply hsimN_get| intros; eassumption|].
  intros b a s2 mo2 s1 mo1 (-> & -> & HR). unfold flQ, fl. auto.
Qed.

Lemma rsimN_upd (R : relS) (Q : unit -> unit -> relS) (f1 : S1 -> S1) (f2 : S2 -> S2) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> Q tt tt (f1 s1) mo1 (f2 s2) mo2) ->
  rsimN R (mupd f1) (mupd f2) Q.
Proof. intros H. apply hsimN_upd. intros s2 mo2 s1 mo1; unfold flQ, fl; apply H. Qed.

Lemma rsimN_pick (R : relS) (n : Z) :
  rsimN R (mpick n) (mpick n) (fun a b s1 mo1 s2 mo2 => a = b /\ R s1 mo1 s2 mo2).
Proof.
  eapply hsimN_conseq; [apply hsimN_pick| intros; eassumption|].
  intros b a s2 mo2 s1 mo1 [E HR]. unfold flQ, fl in *. split; [symmetry; exact E| exact HR].
Qed.

Lemma rsimN_loop {X Y A B} (I : X -> Y -> relS) (Q : A -> B -> relS)
      (body1 : X -> M S1 (X + A)) (body2 : Y -> M S2 (Y + B)) :
  (forall x y, rsimN (I x y) (body1 x) (body2 y)
     (fun r r' s1 mo1 s2 mo2 => match r, r' with
                                | inl x', inl y' => I x' y' s1 mo1 s2 mo2
                                | inr a, inr b => Q a b s1 mo1 s2 mo2
                                | _, _ => False
                                end)) ->
  forall fuel x y, rsimN (I x y) (mloop fuel body1 x) (mloop fuel body2 y) Q.
Proof.
  intros Hb fuel x y.
  apply (hsimN_loop step2 step1 exit2 exit1 Phi2 Phi1 (fun y0 x0 => fl (I x0 y0)) (flQ Q)).
  intros y' x'. eapply hsimN_conseq; [exact (Hb x' y')| intros; assumption|].
  intros [y1|b] [x1|a] s2 mo2 s1 mo1; unfold flQ, fl; cbn; auto.
Qed.

(** the silent law: [m2]'s silent total call, and from every post of it ONE silent path of [m1] (the ANGELIC side)
    into [Q] *)
Lemma rsimN_silent {A B} (R : relS) (m1 : M S1 A) (m2 : M S2 B) (Q : A -> B -> relS) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> tglob step1 Phi1 (m1 s1) mo1 -> tglob step2 Phi2 (m2 s2) mo2 ->
     exists P2, STOT step2 exit2 (m2 s2) mo2 P2
            /\ forall b s2' mo2', P2 b s2' mo2' ->
                 exists a s1' mo1', tpath step1 (m1 s1) mo1 [] (Ok (a, s1')) mo1' /\ Q a b s1' mo1' s2' mo2') ->
  rsimN R m1 m2 Q.
Proof.
  intros H. apply hsimN_silent. intros s2 mo2 s1 mo1 HR G2 G1.
  destruct (H s1 mo1 s2 mo2 HR G1 G2) as (P2 & T2 & HQ). exists P2. split; [exact T2|].
  intros b s2' mo2' HP2. destruct (HQ b s2' mo2' HP2) as (a & s1' & mo1' & Hp & HQ').
  exists a, s1', mo1'. split; [exact Hp|]. unfold flQ, fl. exact HQ'.
Qed.

(** the node law, with [rsim_node]'s premise word for word (only its [m2]-to-[m1] parts are used) *)
Lemma rsimN_node {A B} (n1 n2 : node) (dec1 : resp -> option A) (dec2 : resp -> option B) (R : relS)
    (Q : A -> B -> relS) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> Phi1 n1 mo1 -> Phi2 n2 mo2 ->
     (forall rsp1 mo1' evs, step1 n1 mo1 rsp1 mo1' evs ->
        exists rsp2 mo2', step2 n2 mo2 rsp2 mo2' evs /\
          match dec1 rsp1, dec2 rsp2 with
          | Some a, Some b => Q a b s1 mo1' s2 mo2'
          | None, None => True
          | _, _ => False
          end)
     /\ (forall rsp2 mo2' evs, step2 n2 mo2 rsp2 mo2' evs ->
        exists rsp1 mo1', step1 n1 mo1 rsp1 mo1' evs /\
          match dec1 rsp1, dec2 rsp2 with
          | Some a, Some b => Q a b s1 mo1' s2 mo2'
          | None, None => True
          | _, _ => False
          end)
     /\ (forall code mo1', exit1 n1 mo1 code mo1' -> exists mo2', exit2 n2 mo2 code mo2' /\ m_fs mo2' = m_fs mo1')
     /\ (forall code mo2', exit2 n2 mo2 code mo2' -> exists mo1', exit1 n1 mo1 code mo1' /\ m_fs mo1' = m_fs mo2')) ->
  rsimN R (msys n1 dec1) (msys n2 dec2) Q.
Proof.
  intros H. apply hsimN_node. intros s2 mo2 s1 mo1 HR P2 P1. destruct (H _ _ _ _ HR P1 P2) as (_ & A2 & _ & A4).
  split; [|exact A4].
  intros rsp2 mo2' evs Hst. destruct (A2 _ _ _ Hst) as (rsp1 & mo1' & Hst1 & HM). exists rsp1, mo1'.
  split; [exact Hst1|].
  destruct (dec1 rsp1); destruct (dec2 rsp2); unfold flQ, fl; auto.
Qed.

(** ** 3. The consequence: every complete trace of [m2] is a complete trace of [m1]. No cut. *)

Lemma rsimN_ttrace {A B} (R : relS) (m1 : M S1 A) (m2 : M S2 B) Q s1 mo1 s2 mo2 :
  rsimN R m1 m2 Q -> R s1 mo1 s2 mo2 -> tglob step1 Phi1 (m1 s1) mo1 -> tglob step2 Phi2 (m2 s2) mo2 ->
  forall tr, ttrace step2 exit2 (m2 s2) mo2 tr -> ttrace step1 exit1 (m1 s1) mo1 tr.
Proof.
  intros H21 HR G1 G2 tr Ht.
  destruct (H21 _ _ _ _ HR G2 G1) as [P21 E21].
  apply ttrace_split in Ht. destruct Ht as [Hx|(r & mo' & Hp)].
  - apply ttrace_split. left. exact (E21 _ Hx).
  - destruct (P21 _ _ _ Hp) as (r1 & mo1' & Hp1 & _).
    apply ttrace_split. right. exists r1, mo1'. exact Hp1.
Qed.

(** and the leaves: an [Unr] path of [m2] is an [Unr] path of [m1] with the same events *)
Lemma rsimN_unr {A B} (R : relS) (m1 : M S1 A) (m2 : M S2 B) Q s1 mo1 s2 mo2 :
  rsimN R m1 m2 Q -> R s1 mo1 s2 mo2 -> tglob step1 Phi1 (m1 s1) mo1 -> tglob step2 Phi2 (m2 s2) mo2 ->
  forall tr, (exists mo2', tpath step2 (m2 s2) mo2 tr Unr mo2') -> exists mo1', tpath step1 (m1 s1) mo1 tr Unr mo1'.
Proof.
  intros H21 HR G1 G2 tr [mo2' Hp].
  destruct (H21 _ _ _ _ HR G2 G1) as [P21 _].
  destruct (P21 _ _ _ Hp) as ([|[a s]] & mo1' & Hp1 & HRes); [| destruct HRes].
  exists mo1'. exact Hp1.
Qed.

End BothN.

Arguments rsimN {S1 S2} step1 step2 exit1 exit2 Phi1 Phi2 {A B} R m1 m2 Q.
