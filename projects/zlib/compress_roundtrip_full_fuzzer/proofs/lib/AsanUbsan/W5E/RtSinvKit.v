(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5E/RtSinvKit.v from W5D/RtSinvKit.v, stage md5                                  *)
(** * W5E.RtSinvKit — R1 (c) sinv (       ,           ;           s5,       's             ): a two-sided judgment
      [SJ] that is A4's [rsim] (ZL2.RtPairSim) plus "the two trees' continued trace sets ([tsem], W5E.ImplJA) are
      equal and both keep [sinv]", with the laws A4's proof (ZL2.RtPairADrv) is written in. r1 (F1,           s3b):
      against ImplJA r1 (               a step counts only through a nonempty continuation; sinv is inclusion into
      LIVE branches), with no stop (refusal) on either side as a premise instead of r0's prog_free.

    [SX R m1 m2 Q]: from [R]-related states, with both trees under their [tglob] and no reachable stop ([tstuck]), for
    any leaf continuations [K1] / [K2] that hold the empty trace wherever they are nonempty ([KOK]) and agree (up to
    [t_eq]) on every pair of reachable leaves related by [Q], the two [tsem]s are equal and [sinv] holds on both sides.
    [SJ := rsim /\ SX].  The laws: [SJ_bind] (the rsim half gives each reachable leaf a [Q1]-partner on the other side;
    no stop, so no [tcut]), [SJ_silent] (rsim_silent's posts are a PRODUCT, so any two leaves of one side meet one leaf
    of the other, and the continuation is one trace set on all live sub-branches; dead ones are empty: every
    allocator-internal Pick and every silent answer inside an allocator call is covered here), [SJ_node], [SJ_pick_len]
    / [SJ_pick_cross] (a Pick whose result the post forgets: the cross pairing of the junk Picks is the continuation's
    premise), [SJ_loop], and the structural ones.  Instance facts: a silent node emits no event ([SILEV1/2]). *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJAProofs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.

(* ------------------------------------------------------------------------- *)
(* 1. Trees: the empty trace; live trees have paths; bind; silent trees       *)
(* ------------------------------------------------------------------------- *)

Section OneTree.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.

(** the continued traces hold the empty trace once nonempty, if every reachable leaf's do *)
Lemma tsem_nil : forall {R} (t : itree node R) mo (K : R -> Model -> TSet),
  (forall tr r mo', tpath step t mo tr r mo' -> forall tr1, K r mo' tr1 -> K r mo' []) ->
  forall tr, tsem step nexit t mo K tr -> tsem step nexit t mo K [].
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo K HK tr H; cbn [tsem] in H |- *.
  - assert (Hp0 : tpath step (Ret r) mo [] r mo) by (cbn; repeat split; reflexivity).
    exact (HK [] r mo Hp0 tr H).
  - destruct H as [(code & mo' & Hx & _)|(rsp & mo' & evs & Hst & Hne & _)].
    + left. exists code, mo'. split; [exact Hx| exact I].
    + right. exists rsp, mo', evs. split; [exact Hst|]. split; [exact Hne|]. left. exact I.
  - destruct H as (bs & H). exists bs. refine (IH bs mo K _ tr H).
    intros tr' r mo' Hp. apply (HK tr' r mo'). cbn [tpath]. exists bs. exact Hp.
Qed.

(** a nonempty tsem comes from a path to a leaf with a nonempty continuation, or from an exit *)
Lemma tsem_live_path : forall {R} (t : itree node R) mo (K : R -> Model -> TSet) tr,
  tsem step nexit t mo K tr ->
  (exists tr' r mo' tr1, tpath step t mo tr' r mo' /\ K r mo' tr1) \/ (exists tr', texit step nexit t mo tr').
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo K tr H; cbn [tsem] in H.
  - left. exists [], r, mo, tr. split; [cbn; repeat split; reflexivity| exact H].
  - destruct H as [(code & mo' & Hx & _)|(rsp & mo' & evs & Hst & (tr0 & H0) & _)].
    + right. exists [ExitEv code (Fs.fs_observe (m_fs mo'))]. cbn [texit]. left. exists code, mo'. auto.
    + destruct (IH rsp mo' K tr0 H0) as [(tr' & r & mo'' & tr1 & Hp & HK)|(tr' & Hx)].
      * left. exists (evs ++ tr'), r, mo'', tr1. split; [| exact HK]. cbn [tpath]. exists rsp, mo', evs, tr'. auto.
      * right. exists (evs ++ tr'). cbn [texit]. right. exists rsp, mo', evs, tr'. auto.
  - destruct H as (bs & H). destruct (IH bs mo K tr H) as [(tr' & r & mo' & tr1 & Hp & HK)|(tr' & Hx)].
    + left. exists tr', r, mo', tr1. split; [| exact HK]. cbn [tpath]. exists bs. exact Hp.
    + right. exists tr'. cbn [texit]. exists bs. exact Hx.
Qed.

(** a path to a leaf whose continuation holds [tr1]: the tree's tsem holds the path's events followed by [tr1] *)
Lemma tsem_of_path : forall {R} (t : itree node R) mo (K : R -> Model -> TSet) tr r mo' tr1,
  tpath step t mo tr r mo' -> K r mo' tr1 -> tsem step nexit t mo K (tr ++ tr1).
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo K tr r mo' tr1 Hp HK; cbn [tpath tsem] in Hp |- *.
  - destruct Hp as (-> & -> & ->). exact HK.
  - destruct Hp as (rsp & mo1 & evs & tr' & Hst & Hp & ->). right. exists rsp, mo1, evs. split; [exact Hst|].
    pose proof (IH rsp mo1 K tr' r mo' tr1 Hp HK) as H. split; [exists (tr' ++ tr1); exact H|].
    unfold t_emit. right. exists (tr' ++ tr1). split; [symmetry; apply app_assoc| exact H].
  - destruct Hp as (bs & Hp). exists bs. exact (IH bs mo K tr r mo' tr1 Hp HK).
Qed.

(** sinv of a bind, from the first tree's (continued by the second's traces) and the second's at every leaf *)
Lemma sinv_bind_intro : forall {R1 R2} (t : itree node R1) (h : R1 -> itree node R2) mo (K : R2 -> Model -> TSet),
  sinv step nexit silent t mo (fun r mo' => tsem step nexit (h r) mo' K) ->
  (forall tr r mo', tpath step t mo tr r mo' -> sinv step nexit silent (h r) mo' K) ->
  sinv step nexit silent (bind node t h) mo K.
Proof.
  intros R1 R2 t. induction t as [r|n k IH|k IH]; intros h mo K H Hh; cbn [bind sinv] in H |- *.
  - apply (Hh []). cbn. repeat split; reflexivity.
  - destruct H as (Hsl & Hrec). split.
    + intros Hn. destruct (Hsl Hn) as (Hx & Hsame). split; [exact Hx|].
      intros rsp1 mo1 evs1 rsp2 mo2 evs2 H1 H2 (tr0 & H0).
      destruct (Hsame rsp1 mo1 evs1 rsp2 mo2 evs2 H1 H2) as (E & Hinc).
      { exists tr0. exact (proj1 (tsem_bind step nexit (k rsp2) h mo2 K tr0) H0). }
      split; [exact E|]. intros tr Ht.
      apply (proj2 (tsem_bind step nexit (k rsp2) h mo2 K tr)). apply Hinc.
      exact (proj1 (tsem_bind step nexit (k rsp1) h mo1 K tr) Ht).
    + intros rsp mo' evs Hst. apply (IH rsp h mo' K (Hrec rsp mo' evs Hst)).
      intros tr r mo'' Hp. apply (Hh (evs ++ tr)). cbn [tpath]. exists rsp, mo', evs, tr. auto.
  - destruct H as (Hsame & Hrec). split.
    + intros bs1 bs2 (tr0 & H0) tr Ht.
      apply (proj2 (tsem_bind step nexit (k bs2) h mo K tr)). apply (Hsame bs1 bs2).
      * exists tr0. exact (proj1 (tsem_bind step nexit (k bs2) h mo K tr0) H0).
      * exact (proj1 (tsem_bind step nexit (k bs1) h mo K tr) Ht).
    + intros bs. apply (IH bs h mo K (Hrec bs)).
      intros tr r mo' Hp. apply (Hh tr). cbn [tpath]. exists bs. exact Hp.
Qed.

(** [T] is [T0] where live: inside [T0], and all of [T0] once nonempty *)
Definition SL (T T0 : TSet) : Prop := (forall tr, T tr -> T0 tr) /\ ((exists tr, T tr) -> forall tr, T0 tr -> T tr).

(** a silent tree (every path silent, no exit; the continuation is [T0] at every leaf): every sub-tree's continued
    traces are [T0] where live (a dead sub-tree is empty), and sinv holds *)
Lemma silent_tsem : forall {R} (t : itree node R) mo (K : R -> Model -> TSet) (T0 : TSet),
  (forall n mo1 rsp mo2 evs, silent n -> step n mo1 rsp mo2 evs -> evs = []) ->
  (forall tr, ~ texit step nexit t mo tr) -> (forall tr, T0 tr -> T0 []) ->
  (forall tr r mo', tpath step t mo tr r mo' -> tr = [] /\ t_eq (K r mo') T0) ->
  SL (tsem step nexit t mo K) T0 /\ sinv step nexit silent t mo K.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo K T0 SILEV HX H0 HP; cbn [tsem sinv].
  - assert (Hp0 : tpath step (Ret r) mo [] r mo) by (cbn; repeat split; reflexivity).
    destruct (HP [] r mo Hp0) as (_ & E). split; [| exact I].
    split; [intros tr Ht; exact (proj1 (E tr) Ht)| intros _ tr Ht; exact (proj2 (E tr) Ht)].
  - assert (NX : forall code mo', ~ nexit n mo code mo').
    { intros code mo' Hx. apply (HX [ExitEv code (Fs.fs_observe (m_fs mo'))]). cbn [texit]. left. exists code, mo'. auto. }
    assert (SUB' : forall rsp mo' evs, step n mo rsp mo' evs ->
              SL (tsem step nexit (k rsp) mo' K) T0 /\ sinv step nexit silent (k rsp) mo' K
              /\ ((exists tr, tsem step nexit (k rsp) mo' K tr) -> evs = [])).
    { intros rsp mo' evs Hst.
      assert (HX' : forall tr, ~ texit step nexit (k rsp) mo' tr).
      { intros tr Hx. apply (HX (evs ++ tr)). cbn [texit]. right. exists rsp, mo', evs, tr. auto. }
      assert (LIFT : forall tr r mo'', tpath step (k rsp) mo' tr r mo'' -> tpath step (Vis n k) mo (evs ++ tr) r mo'').
      { intros tr r mo'' Hp. cbn [tpath]. exists rsp, mo', evs, tr. auto. }
      assert (HP' : forall tr r mo'', tpath step (k rsp) mo' tr r mo'' -> tr = [] /\ t_eq (K r mo'') T0).
      { intros tr r mo'' Hp. destruct (HP (evs ++ tr) r mo'' (LIFT tr r mo'' Hp)) as (E & HE).
        split; [destruct evs; [exact E| discriminate E]| exact HE]. }
      destruct (IH rsp mo' K T0 SILEV HX' H0 HP') as (Hsl & Hs). split; [exact Hsl|]. split; [exact Hs|].
      intros (tr & Ht). destruct (tsem_live_path (k rsp) mo' K tr Ht) as [(tr' & r & mo'' & tr1 & Hp & _)|(tr' & Hx)].
      - destruct (HP (evs ++ tr') r mo'' (LIFT tr' r mo'' Hp)) as (E & _). destruct evs; [reflexivity| discriminate E].
      - exfalso. exact (HX' tr' Hx). }
    split; [split|split].
    + intros tr [(code & mo' & Hx & _)|(rsp & mo' & evs & Hst & Hne & Hem)]; [exfalso; exact (NX code mo' Hx)|].
      destruct (SUB' rsp mo' evs Hst) as ((Hin & Hout) & _ & Hev). rewrite (Hev Hne) in Hem.
      destruct Hne as (tr0 & Hne0).
      unfold t_emit in Hem. destruct Hem as [Hpre|(tr' & -> & HT)].
      * apply is_prefix_nil_r in Hpre. subst tr. exact (H0 tr0 (Hin tr0 Hne0)).
      * exact (Hin tr' HT).
    + intros (tr1 & Ht1) tr HT.
      destruct Ht1 as [(code & mo' & Hx & _)|(rsp & mo' & evs & Hst & Hne & _)]; [exfalso; exact (NX code mo' Hx)|].
      destruct (SUB' rsp mo' evs Hst) as ((Hin & Hout) & _ & Hev). right. exists rsp, mo', evs.
      split; [exact Hst|]. split; [exact Hne|]. rewrite (Hev Hne). unfold t_emit. right. exists tr.
      split; [reflexivity| exact (Hout Hne tr HT)].
    + intros Hn. split; [exact NX|]. intros rsp1 mo1 evs1 rsp2 mo2 evs2 H1 H2 Hne2.
      split; [exact (SILEV n mo rsp1 mo1 evs1 Hn H1)|]. intros tr Ht.
      destruct (SUB' rsp1 mo1 evs1 H1) as ((Hin1 & _) & _ & _). destruct (SUB' rsp2 mo2 evs2 H2) as ((_ & Hout2) & _ & _).
      exact (Hout2 Hne2 tr (Hin1 tr Ht)).
    + intros rsp mo' evs Hst. destruct (SUB' rsp mo' evs Hst) as (_ & Hs & _). exact Hs.
  - assert (SUB : forall bs, SL (tsem step nexit (k bs) mo K) T0 /\ sinv step nexit silent (k bs) mo K).
    { intros bs. apply (IH bs mo K T0 SILEV); [| exact H0|].
      - intros tr Hx. apply (HX tr). cbn [texit]. exists bs. exact Hx.
      - intros tr r mo' Hp. apply (HP tr r mo'). cbn [tpath]. exists bs. exact Hp. }
    split; [split|split].
    + intros tr (bs & Ht). exact (proj1 (proj1 (SUB bs)) tr Ht).
    + intros (tr1 & bs0 & Ht1) tr HT. exists bs0.
      exact (proj2 (proj1 (SUB bs0)) (ex_intro _ tr1 Ht1) tr HT).
    + intros bs1 bs2 Hne2 tr Ht. exact (proj2 (proj1 (SUB bs2)) Hne2 tr (proj1 (proj1 (SUB bs1)) tr Ht)).
    + intros bs. exact (proj2 (SUB bs)).
Qed.
End OneTree.

(** the continuation holds the empty trace at every reachable [Ok] leaf where it is nonempty *)
Definition KOK {S A : Type} (step : node -> Model -> resp -> Model -> list event -> Prop)
    (t : itree node (exc (A * S))) (mo : Model) (K : A -> S -> Model -> TSet) : Prop :=
  forall tr a s' mo', tpath step t mo tr (Ok (a, s')) mo' -> forall tr1, K a s' mo' tr1 -> K a s' mo' [].

Lemma kexc_nil : forall {S A : Type} step (t : itree node (exc (A * S))) mo (K : A -> S -> Model -> TSet),
  KOK step t mo K -> forall tr r mo', tpath step t mo tr r mo' -> forall tr1, kexc K r mo' tr1 -> kexc K r mo' [].
Proof.
  intros S A step t mo K H tr [|[a s']] mo' Hp tr1 H1; cbn [kexc fst snd] in H1 |- *; [reflexivity|].
  exact (H tr a s' mo' Hp tr1 H1).
Qed.

(** a leaf of one side of an [hsim] has a [Q]-partner leaf on the other side when the other side cannot stop *)
Lemma hsim_partner : forall {Sa Sb A B : Type} stepa stepb exita exitb (Phia Phib : node -> Model -> Prop)
    (R : Sa -> Model -> Sb -> Model -> Prop) (ma : M Sa A) (mb : M Sb B) (Q : A -> B -> Sa -> Model -> Sb -> Model -> Prop)
    sa moa sb mob tr x sa' moa',
  hsim stepa stepb exita exitb Phia Phib R ma mb Q -> R sa moa sb mob ->
  tglob stepa Phia (ma sa) moa -> tglob stepb Phib (mb sb) mob ->
  (forall tr0, ~ tstuck stepb (mb sb) mob tr0) ->
  tpath stepa (ma sa) moa tr (Ok (x, sa')) moa' ->
  exists y sb' mob', tpath stepb (mb sb) mob tr (Ok (y, sb')) mob' /\ Q x y sa' moa' sb' mob'.
Proof.
  intros Sa Sb A B stepa stepb exita exitb Phia Phib R ma mb Q sa moa sb mob tr x sa' moa' H HR Ga Gb NS Hp.
  destruct (proj1 (H sa moa sb mob HR Ga Gb) tr (Ok (x, sa')) moa' Hp) as [(rb & mob' & Hpb & Hres)|Hc].
  - destruct rb as [|[y sb']]; cbn in Hres; [contradiction|]. exists y, sb', mob'. split; [exact Hpb| exact Hres].
  - exfalso. destruct Hc as (tr0 & tr1 & _ & Hs). exact (NS tr0 Hs).
Qed.

(** a system call node's continued traces, with its decoded leaf (r1: a step counts through a nonempty leaf) *)
Lemma tsem_msys : forall {St A : Type} step nexit n (dec : resp -> option A) (s : St) mo (K : exc (A * St) -> Model -> TSet),
  t_eq (tsem step nexit (msys n dec s) mo K)
       (fun tr => (exists code mo', nexit n mo code mo' /\ is_prefix tr [ExitEv code (Fs.fs_observe (m_fs mo'))])
                  \/ (exists rsp mo' evs, step n mo rsp mo' evs
                        /\ (exists tr0, K (match dec rsp with Some a => Ok (a, s) | None => Unr end) mo' tr0)
                        /\ t_emit evs (K (match dec rsp with Some a => Ok (a, s) | None => Unr end) mo') tr)).
Proof.
  intros St A step nexit n dec s mo K tr. unfold msys, enode. cbn [tsem]. split.
  - intros [Hx|(rsp & mo' & evs & Hst & Hne & Hem)]; [left; exact Hx|]. right. exists rsp, mo', evs. split; [exact Hst|].
    destruct (dec rsp); cbn [tsem] in Hne, Hem; split; [exact Hne| exact Hem| exact Hne| exact Hem].
  - intros [Hx|(rsp & mo' & evs & Hst & Hne & Hem)]; [left; exact Hx|]. right. exists rsp, mo', evs. split; [exact Hst|].
    destruct (dec rsp); cbn [tsem]; split; [exact Hne| exact Hem| exact Hne| exact Hem].
Qed.

Lemma tpath_msys_some : forall {St A : Type} step n (dec : resp -> option A) (s : St) mo rsp mo' evs a,
  step n mo rsp mo' evs -> dec rsp = Some a -> tpath step (msys n dec s) mo (evs ++ []) (Ok (a, s)) mo'.
Proof.
  intros St A step n dec s mo rsp mo' evs a Hst Hd. unfold msys, enode. cbn [tpath].
  exists rsp, mo', evs, []. split; [exact Hst|]. split; [| reflexivity]. rewrite Hd. cbn. repeat split; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2. The judgment                                                           *)
(* ------------------------------------------------------------------------- *)

Section Both.
Context {S1 S2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (exit1 exit2 : node -> Model -> word -> Model -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Variable silent : node -> Prop.
(** a silent node emits no event (at the instance: Lib/Nodes' memory arms are [evs = [] /\ ..]) *)
Hypothesis SILEV1 : forall n mo1 rsp mo2 evs, silent n -> step1 n mo1 rsp mo2 evs -> evs = [].
Hypothesis SILEV2 : forall n mo1 rsp mo2 evs, silent n -> step2 n mo1 rsp mo2 evs -> evs = [].

Local Notation relT := (S1 -> Model -> S2 -> Model -> Prop).
Local Notation rsimB := (rsim step1 step2 exit1 exit2 Phi1 Phi2).

Definition SX {A B} (R : relT) (m1 : M S1 A) (m2 : M S2 B) (Q : A -> B -> relT) : Prop :=
  forall s1 mo1 s2 mo2 (K1 : A -> S1 -> Model -> TSet) (K2 : B -> S2 -> Model -> TSet),
    R s1 mo1 s2 mo2 ->
    tglob step1 Phi1 (m1 s1) mo1 -> tglob step2 Phi2 (m2 s2) mo2 ->
    (forall tr, ~ tstuck step1 (m1 s1) mo1 tr) -> (forall tr, ~ tstuck step2 (m2 s2) mo2 tr) ->
    KOK step1 (m1 s1) mo1 K1 -> KOK step2 (m2 s2) mo2 K2 ->
    (forall tr1 a s1' mo1' tr2 b s2' mo2',
       tpath step1 (m1 s1) mo1 tr1 (Ok (a, s1')) mo1' -> tpath step2 (m2 s2) mo2 tr2 (Ok (b, s2')) mo2' ->
       Q a b s1' mo1' s2' mo2' -> t_eq (K1 a s1' mo1') (K2 b s2' mo2')) ->
    t_eq (tsem step1 exit1 (m1 s1) mo1 (kexc K1)) (tsem step2 exit2 (m2 s2) mo2 (kexc K2))
    /\ sinv step1 exit1 silent (m1 s1) mo1 (kexc K1) /\ sinv step2 exit2 silent (m2 s2) mo2 (kexc K2).

Definition SJ {A B} (R : relT) (m1 : M S1 A) (m2 : M S2 B) (Q : A -> B -> relT) : Prop :=
  rsimB R m1 m2 Q /\ SX R m1 m2 Q.

(** *** structural laws *)

Lemma SJ_conseq {A B} (R R' : relT) (m1 : M S1 A) (m2 : M S2 B) (Q Q' : A -> B -> relT) :
  SJ R m1 m2 Q -> (forall s1 mo1 s2 mo2, R' s1 mo1 s2 mo2 -> R s1 mo1 s2 mo2) ->
  (forall a b s1 mo1 s2 mo2, Q a b s1 mo1 s2 mo2 -> Q' a b s1 mo1 s2 mo2) -> SJ R' m1 m2 Q'.
Proof.
  intros [Hr Hx] HR HQ. split; [eapply rsim_conseq; eauto|].
  intros s1 mo1 s2 mo2 K1 K2 HR' G1 G2 P1 P2 O1 O2 KQ. apply (Hx s1 mo1 s2 mo2 K1 K2 (HR _ _ _ _ HR') G1 G2 P1 P2 O1 O2).
  intros tr1 a s1' mo1' tr2 b s2' mo2' Hp1 Hp2 Hq. exact (KQ tr1 a s1' mo1' tr2 b s2' mo2' Hp1 Hp2 (HQ _ _ _ _ _ _ Hq)).
Qed.

Lemma SJ_pre {A B} (R R' : relT) (m1 : M S1 A) (m2 : M S2 B) (Q : A -> B -> relT) :
  SJ R m1 m2 Q -> (forall s1 mo1 s2 mo2, R' s1 mo1 s2 mo2 -> R s1 mo1 s2 mo2) -> SJ R' m1 m2 Q.
Proof. intros H HR. eapply SJ_conseq; eauto. Qed.

Lemma SJ_post {A B} (R : relT) (m1 : M S1 A) (m2 : M S2 B) (Q Q' : A -> B -> relT) :
  SJ R m1 m2 Q -> (forall a b s1 mo1 s2 mo2, Q a b s1 mo1 s2 mo2 -> Q' a b s1 mo1 s2 mo2) -> SJ R m1 m2 Q'.
Proof. intros H HQ. eapply SJ_conseq; eauto. Qed.

Lemma SJ_ret {A B} (R : relT) (a : A) (b : B) (Q : A -> B -> relT) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> Q a b s1 mo1 s2 mo2) -> SJ R (mret a) (mret b) Q.
Proof.
  intros H. split; [apply rsim_ret; exact H|].
  intros s1 mo1 s2 mo2 K1 K2 HR _ _ _ _ _ _ KQ. unfold mret. cbn [tsem kexc fst snd sinv].
  split; [|split; exact I].
  apply (KQ [] a s1 mo1 [] b s2 mo2); [cbn; repeat split; reflexivity| cbn; repeat split; reflexivity| exact (H _ _ _ _ HR)].
Qed.

Lemma SJ_munr {A B} (R : relT) (Q : A -> B -> relT) : SJ R (munr (A:=A)) (munr (A:=B)) Q.
Proof.
  split; [apply rsim_munr|]. intros s1 mo1 s2 mo2 K1 K2 _ _ _ _ _ _ _ _. unfold munr. cbn [tsem kexc sinv].
  split; [apply t_eq_refl| split; exact I].
Qed.

Lemma SJ_false {A B} (m1 : M S1 A) (m2 : M S2 B) Q : SJ (fun _ _ _ _ => False) m1 m2 Q.
Proof. split; [apply rsim_false| intros s1 mo1 s2 mo2 K1 K2 []]. Qed.

Lemma SJ_pure {A B} (R : relT) (phi : Prop) (m1 : M S1 A) (m2 : M S2 B) Q :
  (phi -> SJ R m1 m2 Q) -> SJ (fun s1 mo1 s2 mo2 => phi /\ R s1 mo1 s2 mo2) m1 m2 Q.
Proof.
  intros H. split; [apply rsim_pure; intros Hp; exact (proj1 (H Hp))|].
  intros s1 mo1 s2 mo2 K1 K2 [Hp HR]. exact (proj2 (H Hp) s1 mo1 s2 mo2 K1 K2 HR).
Qed.

Lemma SJ_exI {A B X} (R : X -> relT) (m1 : M S1 A) (m2 : M S2 B) Q :
  (forall x, SJ (R x) m1 m2 Q) -> SJ (fun s1 mo1 s2 mo2 => exists x, R x s1 mo1 s2 mo2) m1 m2 Q.
Proof.
  intros H. split; [apply rsim_exI; intros x; exact (proj1 (H x))|].
  intros s1 mo1 s2 mo2 K1 K2 [x HR]. exact (proj2 (H x) s1 mo1 s2 mo2 K1 K2 HR).
Qed.

Lemma SJ_if {A B} (b : bool) (R : relT) (m1 m1' : M S1 A) (m2 m2' : M S2 B) Q :
  (b = true -> SJ R m1 m2 Q) -> (b = false -> SJ R m1' m2' Q) ->
  SJ R (if b then m1 else m1') (if b then m2 else m2') Q.
Proof. intros H1 H2. destruct b; auto. Qed.

Lemma SJ_get (R : relT) :
  SJ R mget mget (fun a b s1 mo1 s2 mo2 => a = s1 /\ b = s2 /\ R s1 mo1 s2 mo2).
Proof.
  split; [apply rsim_get|]. intros s1 mo1 s2 mo2 K1 K2 HR _ _ _ _ _ _ KQ. unfold mget. cbn [tsem kexc fst snd sinv].
  split; [|split; exact I].
  apply (KQ [] s1 s1 mo1 [] s2 s2 mo2); [cbn; repeat split; reflexivity| cbn; repeat split; reflexivity|].
  split; [reflexivity|]. split; [reflexivity| exact HR].
Qed.

Lemma SJ_upd (R : relT) (Q : unit -> unit -> relT) (f1 : S1 -> S1) (f2 : S2 -> S2) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> Q tt tt (f1 s1) mo1 (f2 s2) mo2) -> SJ R (mupd f1) (mupd f2) Q.
Proof.
  intros H. split; [apply rsim_upd; exact H|]. intros s1 mo1 s2 mo2 K1 K2 HR _ _ _ _ _ _ KQ. unfold mupd.
  cbn [tsem kexc fst snd sinv]. split; [|split; exact I].
  apply (KQ [] tt (f1 s1) mo1 [] tt (f2 s2) mo2); [cbn; repeat split; reflexivity| cbn; repeat split; reflexivity|].
  exact (H _ _ _ _ HR).
Qed.

(** *** bind *)

Lemma SJ_bind {A B A' B'} (R : relT) (m1 : M S1 A) (m2 : M S2 B) (Q1 : A -> B -> relT)
      (k1 : A -> M S1 A') (k2 : B -> M S2 B') (Q : A' -> B' -> relT) :
  SJ R m1 m2 Q1 -> (forall a b, SJ (Q1 a b) (k1 a) (k2 b) Q) -> SJ R (mbind m1 k1) (mbind m2 k2) Q.
Proof.
  intros [Hr Hx] Hk. split; [eapply rsim_bind; [exact Hr| intros a b; exact (proj1 (Hk a b))]|].
  intros s1 mo1 s2 mo2 K1 K2 HR G1 G2 P1 P2 O1 O2 KQ.
  pose (h1 := fun r : exc (A * S1) => match r with Unr => Ret Unr | Ok p => k1 (fst p) (snd p) end).
  pose (h2 := fun r : exc (B * S2) => match r with Unr => Ret Unr | Ok p => k2 (fst p) (snd p) end).
  change (mbind m1 k1 s1) with (bind node (m1 s1) h1) in G1, P1, O1, KQ |- *.
  change (mbind m2 k2 s2) with (bind node (m2 s2) h2) in G2, P2, O2, KQ |- *.
  pose proof (tglob_bind_l step1 Phi1 (m1 s1) h1 mo1 G1) as G1'.
  pose proof (tglob_bind_l step2 Phi2 (m2 s2) h2 mo2 G2) as G2'.
  assert (P1' : forall tr, ~ tstuck step1 (m1 s1) mo1 tr).
  { intros tr Hs. exact (P1 tr (tstuck_bind_l step1 (m1 s1) h1 mo1 tr Hs)). }
  assert (P2' : forall tr, ~ tstuck step2 (m2 s2) mo2 tr).
  { intros tr Hs. exact (P2 tr (tstuck_bind_l step2 (m2 s2) h2 mo2 tr Hs)). }
  (* the second premise at a reachable pair of leaves *)
  assert (AT : forall tr1 a s1' mo1' tr2 b s2' mo2',
             tpath step1 (m1 s1) mo1 tr1 (Ok (a, s1')) mo1' -> tpath step2 (m2 s2) mo2 tr2 (Ok (b, s2')) mo2' ->
             Q1 a b s1' mo1' s2' mo2' ->
             t_eq (tsem step1 exit1 (k1 a s1') mo1' (kexc K1)) (tsem step2 exit2 (k2 b s2') mo2' (kexc K2))
             /\ sinv step1 exit1 silent (k1 a s1') mo1' (kexc K1) /\ sinv step2 exit2 silent (k2 b s2') mo2' (kexc K2)).
  { intros tr1 a s1' mo1' tr2 b s2' mo2' Hp1 Hp2 Hq.
    apply (proj2 (Hk a b) s1' mo1' s2' mo2' K1 K2 Hq).
    - exact (tglob_bind_r step1 Phi1 (m1 s1) h1 mo1 tr1 (Ok (a, s1')) mo1' G1 Hp1).
    - exact (tglob_bind_r step2 Phi2 (m2 s2) h2 mo2 tr2 (Ok (b, s2')) mo2' G2 Hp2).
    - intros tr Hs. exact (P1 (tr1 ++ tr) (tstuck_bind_r step1 (m1 s1) h1 mo1 tr1 (Ok (a, s1')) mo1' tr Hp1 Hs)).
    - intros tr Hs. exact (P2 (tr2 ++ tr) (tstuck_bind_r step2 (m2 s2) h2 mo2 tr2 (Ok (b, s2')) mo2' tr Hp2 Hs)).
    - intros tr a' s1'' mo1'' Hp.
      exact (O1 (tr1 ++ tr) a' s1'' mo1'' (tpath_bind_intro step1 (m1 s1) h1 mo1 tr1 _ mo1' tr _ mo1'' Hp1 Hp)).
    - intros tr b' s2'' mo2'' Hp.
      exact (O2 (tr2 ++ tr) b' s2'' mo2'' (tpath_bind_intro step2 (m2 s2) h2 mo2 tr2 _ mo2' tr _ mo2'' Hp2 Hp)).
    - intros tr1' a' s1'' mo1'' tr2' b' s2'' mo2'' Hq1 Hq2 Hq'.
      apply (KQ (tr1 ++ tr1') a' s1'' mo1'' (tr2 ++ tr2') b' s2'' mo2''); [| | exact Hq'].
      + exact (tpath_bind_intro step1 (m1 s1) h1 mo1 tr1 _ mo1' tr1' _ mo1'' Hp1 Hq1).
      + exact (tpath_bind_intro step2 (m2 s2) h2 mo2 tr2 _ mo2' tr2' _ mo2'' Hp2 Hq2). }
  pose (K1' := fun (a : A) (s : S1) (mo : Model) => tsem step1 exit1 (k1 a s) mo (kexc K1)).
  pose (K2' := fun (b : B) (s : S2) (mo : Model) => tsem step2 exit2 (k2 b s) mo (kexc K2)).
  assert (O1' : KOK step1 (m1 s1) mo1 K1').
  { intros tr a s1' mo1' Hp tr1 H1. unfold K1' in H1 |- *. cbv beta in H1 |- *.
    refine (tsem_nil step1 exit1 (k1 a s1') mo1' (kexc K1) _ tr1 H1).
    intros tr' r mo'' Hp' tr2 H2.
    exact (kexc_nil step1 (bind node (m1 s1) h1) mo1 K1 O1 (tr ++ tr') r mo''
             (tpath_bind_intro step1 (m1 s1) h1 mo1 tr _ mo1' tr' _ mo'' Hp Hp') tr2 H2). }
  assert (O2' : KOK step2 (m2 s2) mo2 K2').
  { intros tr b s2' mo2' Hp tr1 H1. unfold K2' in H1 |- *. cbv beta in H1 |- *.
    refine (tsem_nil step2 exit2 (k2 b s2') mo2' (kexc K2) _ tr1 H1).
    intros tr' r mo'' Hp' tr2 H2.
    exact (kexc_nil step2 (bind node (m2 s2) h2) mo2 K2 O2 (tr ++ tr') r mo''
             (tpath_bind_intro step2 (m2 s2) h2 mo2 tr _ mo2' tr' _ mo'' Hp Hp') tr2 H2). }
  assert (KQ' : forall tr1 a s1' mo1' tr2 b s2' mo2',
             tpath step1 (m1 s1) mo1 tr1 (Ok (a, s1')) mo1' -> tpath step2 (m2 s2) mo2 tr2 (Ok (b, s2')) mo2' ->
             Q1 a b s1' mo1' s2' mo2' -> t_eq (K1' a s1' mo1') (K2' b s2' mo2')).
  { intros tr1 a s1' mo1' tr2 b s2' mo2' Hp1 Hp2 Hq. exact (proj1 (AT tr1 a s1' mo1' tr2 b s2' mo2' Hp1 Hp2 Hq)). }
  destruct (Hx s1 mo1 s2 mo2 K1' K2' HR G1' G2' P1' P2' O1' O2' KQ') as (Heq & Hs1 & Hs2).
  assert (E1 : forall r mo', t_eq (tsem step1 exit1 (h1 r) mo' (kexc K1)) (kexc K1' r mo')).
  { intros [|[a s]] mo'; unfold h1, K1'; cbn [kexc tsem fst snd]; apply t_eq_refl. }
  assert (E2 : forall r mo', t_eq (tsem step2 exit2 (h2 r) mo' (kexc K2)) (kexc K2' r mo')).
  { intros [|[b s]] mo'; unfold h2, K2'; cbn [kexc tsem fst snd]; apply t_eq_refl. }
  split; [|split].
  - eapply t_eq_trans; [apply (tsem_bind step1 exit1 (m1 s1) h1 mo1 (kexc K1))|].
    eapply t_eq_trans; [apply (tsem_ext step1 exit1 (m1 s1) mo1 _ _ E1)|].
    eapply t_eq_trans; [exact Heq|].
    eapply t_eq_trans; [apply t_eq_sym; apply (tsem_ext step2 exit2 (m2 s2) mo2 _ _ E2)|].
    apply t_eq_sym. apply (tsem_bind step2 exit2 (m2 s2) h2 mo2 (kexc K2)).
  - apply sinv_bind_intro.
    + apply (sinv_ext step1 exit1 silent (m1 s1) mo1 (kexc K1')); [| exact Hs1].
      intros r mo'. apply t_eq_sym. exact (E1 r mo').
    + intros tr [|[a s1']] mo1' Hp; unfold h1; cbn [sinv fst snd]; [exact I|].
      destruct (hsim_partner step1 step2 exit1 exit2 Phi1 Phi2 R m1 m2 Q1 s1 mo1 s2 mo2 tr a s1' mo1'
                  (proj1 Hr) HR G1' G2' P2' Hp) as (b & s2' & mo2' & Hp2 & Hq).
      exact (proj1 (proj2 (AT tr a s1' mo1' tr b s2' mo2' Hp Hp2 Hq))).
  - apply sinv_bind_intro.
    + apply (sinv_ext step2 exit2 silent (m2 s2) mo2 (kexc K2')); [| exact Hs2].
      intros r mo'. apply t_eq_sym. exact (E2 r mo').
    + intros tr [|[b s2']] mo2' Hp; unfold h2; cbn [sinv fst snd]; [exact I|].
      destruct (hsim_partner step2 step1 exit2 exit1 Phi2 Phi1 (fl R) m2 m1 (flQ Q1) s2 mo2 s1 mo1 tr b s2' mo2'
                  (proj2 Hr) HR G2' G1' P1' Hp) as (a & s1' & mo1' & Hp1 & Hq).
      exact (proj2 (proj2 (AT tr a s1' mo1' tr b s2' mo2' Hp1 Hp Hq))).
Qed.

Lemma SJ_bind_eq {A A' B'} (R : relT) (m1 : M S1 A) (m2 : M S2 A) (R1 : A -> relT)
      (k1 : A -> M S1 A') (k2 : A -> M S2 B') (Q : A' -> B' -> relT) :
  SJ R m1 m2 (fun a b s1 mo1 s2 mo2 => a = b /\ R1 a s1 mo1 s2 mo2) ->
  (forall a, SJ (R1 a) (k1 a) (k2 a) Q) -> SJ R (mbind m1 k1) (mbind m2 k2) Q.
Proof.
  intros H1 H2. eapply SJ_bind; [exact H1|]. intros a b. apply (SJ_pure (R1 a) (a = b)). intros <-. apply H2.
Qed.

(** *** a silent step: rsim_silent's premise, whose posts are a product *)

Lemma SJ_silent {A B} (R : relT) (m1 : M S1 A) (m2 : M S2 B) (Q : A -> B -> relT) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> tglob step1 Phi1 (m1 s1) mo1 -> tglob step2 Phi2 (m2 s2) mo2 ->
     exists P1 P2, STOT step1 exit1 (m1 s1) mo1 P1
               /\ STOT step2 exit2 (m2 s2) mo2 P2
               /\ forall a s1' mo1' b s2' mo2', P1 a s1' mo1' -> P2 b s2' mo2' -> Q a b s1' mo1' s2' mo2') ->
  SJ R m1 m2 Q.
Proof.
  intros H. split; [apply rsim_silent; exact H|].
  intros s1 mo1 s2 mo2 K1 K2 HR G1 G2 P1 P2 O1 O2 KQ.
  destruct (H s1 mo1 s2 mo2 HR G1 G2) as (Po1 & Po2 & (T1p & T1x & T1e) & (T2p & T2x & T2e) & HQ).
  destruct T1e as [(r1 & m1' & Hp1)|Hs1]; [| exfalso; exact (P1 [] Hs1)].
  destruct (T1p [] r1 m1' Hp1) as (_ & a1 & s1a & -> & Pa1).
  destruct T2e as [(r2 & m2' & Hp2)|Hs2]; [| exfalso; exact (P2 [] Hs2)].
  destruct (T2p [] r2 m2' Hp2) as (_ & b2 & s2b & -> & Pb2).
  pose (T0 := K2 b2 s2b m2').
  assert (T0nil : forall tr, T0 tr -> T0 []) by exact (O2 [] b2 s2b m2' Hp2).
  assert (E12 : t_eq (K1 a1 s1a m1') T0) by exact (KQ [] a1 s1a m1' [] b2 s2b m2' Hp1 Hp2 (HQ _ _ _ _ _ _ Pa1 Pb2)).
  assert (HP1 : forall tr r mo', tpath step1 (m1 s1) mo1 tr r mo' -> tr = [] /\ t_eq (kexc K1 r mo') T0).
  { intros tr r mo' Hp. destruct (T1p tr r mo' Hp) as (E & a & s' & -> & Pa). split; [exact E|]. cbn [kexc fst snd].
    exact (KQ tr a s' mo' [] b2 s2b m2' Hp Hp2 (HQ _ _ _ _ _ _ Pa Pb2)). }
  assert (HP2 : forall tr r mo', tpath step2 (m2 s2) mo2 tr r mo' -> tr = [] /\ t_eq (kexc K2 r mo') T0).
  { intros tr r mo' Hp. destruct (T2p tr r mo' Hp) as (E & b & s' & -> & Pb). split; [exact E|]. cbn [kexc fst snd].
    eapply t_eq_trans; [apply t_eq_sym; exact (KQ [] a1 s1a m1' tr b s' mo' Hp1 Hp (HQ _ _ _ _ _ _ Pa1 Pb))|].
    exact E12. }
  destruct (silent_tsem step1 exit1 silent (m1 s1) mo1 (kexc K1) T0 SILEV1 T1x T0nil HP1) as ((In1 & Out1) & Hs1).
  destruct (silent_tsem step2 exit2 silent (m2 s2) mo2 (kexc K2) T0 SILEV2 T2x T0nil HP2) as ((In2 & Out2) & Hs2).
  (* each side's tsem is T0: inside it, and all of it, through the leaf its one path reaches *)
  assert (Full1 : forall tr, T0 tr -> tsem step1 exit1 (m1 s1) mo1 (kexc K1) tr).
  { intros tr HT. apply Out1; [| exact HT]. exists ([] ++ tr).
    apply (tsem_of_path step1 exit1 (m1 s1) mo1 (kexc K1) [] (Ok (a1, s1a)) m1' tr Hp1). cbn [kexc fst snd].
    exact (proj2 (E12 tr) HT). }
  assert (Full2 : forall tr, T0 tr -> tsem step2 exit2 (m2 s2) mo2 (kexc K2) tr).
  { intros tr HT. apply Out2; [| exact HT]. exists ([] ++ tr).
    apply (tsem_of_path step2 exit2 (m2 s2) mo2 (kexc K2) [] (Ok (b2, s2b)) m2' tr Hp2). cbn [kexc fst snd]. exact HT. }
  split; [| split; [exact Hs1| exact Hs2]].
  intros tr. split; [intros Ht; exact (Full2 tr (In1 tr Ht))| intros Ht; exact (Full1 tr (In2 tr Ht))].
Qed.

(** *** a Pick whose result the post forgets, keeping the choices' length (a window's junk is as long as the
    window); the junk Picks then relate their continuations for EVERY pair of choices *)

Lemma rsim_pick_len (R : relT) (n : Z) :
  rsimB R (mpick n) (mpick n)
    (fun a b s1 mo1 s2 mo2 => length a = Z.to_nat n /\ length b = Z.to_nat n /\ R s1 mo1 s2 mo2).
Proof.
  split.
  - intros s1 mo1 s2 mo2 HR _ _. split.
    + intros tr ra moa' Hp. unfold mpick in Hp. cbn [tpath] in Hp. destruct Hp as (bs & <- & -> & ->).
      left. exists (Ok (fit n bs, s2)), mo2. split.
      * unfold mpick. cbn [tpath]. exists bs. repeat split; reflexivity.
      * cbn [RES]. split; [apply fit_length|]. split; [apply fit_length| exact HR].
    + intros tr Hx. unfold mpick in Hx. cbn [texit] in Hx. destruct Hx as (bs & Hx). exact (False_ind _ Hx).
  - intros s2 mo2 s1 mo1 HR _ _. split.
    + intros tr ra moa' Hp. unfold mpick in Hp. cbn [tpath] in Hp. destruct Hp as (bs & <- & -> & ->).
      left. exists (Ok (fit n bs, s1)), mo1. split.
      * unfold mpick. cbn [tpath]. exists bs. repeat split; reflexivity.
      * cbn [RES]. unfold flQ, fl. split; [apply fit_length|]. split; [apply fit_length| exact HR].
    + intros tr Hx. unfold mpick in Hx. cbn [texit] in Hx. destruct Hx as (bs & Hx). exact (False_ind _ Hx).
Qed.

Lemma SJ_pick_len (R : relT) (n : Z) :
  SJ R (mpick n) (mpick n)
    (fun a b s1 mo1 s2 mo2 => length a = Z.to_nat n /\ length b = Z.to_nat n /\ R s1 mo1 s2 mo2).
Proof.
  split; [apply rsim_pick_len|].
  intros s1 mo1 s2 mo2 K1 K2 HR _ _ _ _ _ _ KQ. unfold mpick. cbn [tsem kexc fst snd sinv].
  assert (P1 : forall bs, tpath step1 (Pick (fun bs0 => Ret (Ok (fit n bs0, s1)))) mo1 [] (Ok (fit n bs, s1)) mo1).
  { intros bs. cbn [tpath]. exists bs. repeat split; reflexivity. }
  assert (P2 : forall bs, tpath step2 (Pick (fun bs0 => Ret (Ok (fit n bs0, s2)))) mo2 [] (Ok (fit n bs, s2)) mo2).
  { intros bs. cbn [tpath]. exists bs. repeat split; reflexivity. }
  assert (X : forall bs1 bs2, t_eq (K1 (fit n bs1) s1 mo1) (K2 (fit n bs2) s2 mo2)).
  { intros bs1 bs2. exact (KQ [] _ s1 mo1 [] _ s2 mo2 (P1 bs1) (P2 bs2)
                             (conj (fit_length n bs1) (conj (fit_length n bs2) HR))). }
  split; [|split].
  - intros tr. split.
    + intros (bs & Ht). exists bs. exact (proj1 (X bs bs tr) Ht).
    + intros (bs & Ht). exists bs. exact (proj2 (X bs bs tr) Ht).
  - split; [| intros; exact I]. intros bs1 bs2 _ tr Ht.
    exact (proj2 (X bs2 bs2 tr) (proj1 (X bs1 bs2 tr) Ht)).
  - split; [| intros; exact I]. intros bs1 bs2 _ tr Ht.
    exact (proj1 (X bs1 bs2 tr) (proj2 (X bs1 bs1 tr) Ht)).
Qed.

Lemma SJ_pick_cross {B C} (R : relT) (n : Z) (k1 : list Z -> M S1 B) (k2 : list Z -> M S2 C) Q :
  (forall bs1 bs2, length bs1 = Z.to_nat n -> length bs2 = Z.to_nat n -> SJ R (k1 bs1) (k2 bs2) Q) ->
  SJ R (mbind (mpick n) k1) (mbind (mpick n) k2) Q.
Proof.
  intros H. eapply SJ_bind; [apply SJ_pick_len|]. intros a b.
  apply (SJ_pure (fun s1 mo1 s2 mo2 => length b = Z.to_nat n /\ R s1 mo1 s2 mo2) (length a = Z.to_nat n)).
  intros La. apply (SJ_pure R (length b = Z.to_nat n)). intros Lb. exact (H a b La Lb).
Qed.

(** *** loops *)

Lemma SJ_loop {X Y A B} (I : X -> Y -> relT) (Q : A -> B -> relT)
      (body1 : X -> M S1 (X + A)) (body2 : Y -> M S2 (Y + B)) :
  (forall x y, SJ (I x y) (body1 x) (body2 y)
     (fun r r' s1 mo1 s2 mo2 => match r, r' with
                                | inl x', inl y' => I x' y' s1 mo1 s2 mo2
                                | inr a, inr b => Q a b s1 mo1 s2 mo2
                                | _, _ => False
                                end)) ->
  forall fuel x y, SJ (I x y) (mloop fuel body1 x) (mloop fuel body2 y) Q.
Proof.
  intros Hb fuel. induction fuel as [|fuel IH]; intros x y; cbn [mloop].
  - apply SJ_munr.
  - eapply SJ_bind; [exact (Hb x y)|]. intros [x'|a] [y'|b]; cbn beta iota.
    + apply IH.
    + eapply SJ_pre; [apply (SJ_false (mloop fuel body1 x') (mret b))| intros s1 mo1 s2 mo2 []].
    + eapply SJ_pre; [apply (SJ_false (mret a) (mloop fuel body2 y'))| intros s1 mo1 s2 mo2 []].
    + apply SJ_ret. intros; assumption.
Qed.

(** *** an observable node: the two sides step alike, and the node is not silent *)

Lemma SJ_node {A B} (n1 n2 : node) (dec1 : resp -> option A) (dec2 : resp -> option B) (R : relT)
    (Q : A -> B -> relT) :
  ~ silent n1 -> ~ silent n2 ->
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
  SJ R (msys n1 dec1) (msys n2 dec2) Q.
Proof.
  intros NS1 NS2 H. split; [apply rsim_node; exact H|].
  intros s1 mo1 s2 mo2 K1 K2 HR G1 G2 _ _ _ _ KQ.
  assert (Ph1 : Phi1 n1 mo1) by (unfold msys, enode in G1; cbn [tglob] in G1; exact (proj1 G1)).
  assert (Ph2 : Phi2 n2 mo2) by (unfold msys, enode in G2; cbn [tglob] in G2; exact (proj1 G2)).
  destruct (H s1 mo1 s2 mo2 HR Ph1 Ph2) as (F12 & F21 & X12 & X21).
  assert (LEAF : forall rsp1 mo1' rsp2 mo2' evs,
            step1 n1 mo1 rsp1 mo1' evs -> step2 n2 mo2 rsp2 mo2' evs ->
            match dec1 rsp1, dec2 rsp2 with
            | Some a, Some b => Q a b s1 mo1' s2 mo2'
            | None, None => True
            | _, _ => False
            end ->
            t_eq (kexc K1 (match dec1 rsp1 with Some a => Ok (a, s1) | None => Unr end) mo1')
                 (kexc K2 (match dec2 rsp2 with Some b => Ok (b, s2) | None => Unr end) mo2')).
  { intros rsp1 mo1' rsp2 mo2' evs S1' S2' HM.
    destruct (dec1 rsp1) as [a|] eqn:D1; destruct (dec2 rsp2) as [b|] eqn:D2; cbn in HM; try contradiction;
      cbn [kexc fst snd]; [| apply t_eq_refl].
    exact (KQ (evs ++ []) a s1 mo1' (evs ++ []) b s2 mo2' (tpath_msys_some step1 n1 dec1 s1 mo1 rsp1 mo1' evs a S1' D1)
             (tpath_msys_some step2 n2 dec2 s2 mo2 rsp2 mo2' evs b S2' D2) HM). }
  split; [|split].
  - eapply t_eq_trans; [apply tsem_msys|]. eapply t_eq_trans; [|apply t_eq_sym; apply tsem_msys].
    intros tr. split.
    + intros [(code & mo1' & Hx & Hpre)|(rsp1 & mo1' & evs & Hst & (tr0 & Hne) & Hem)].
      * destruct (X12 code mo1' Hx) as (mo2' & Hx2 & Efs). left. exists code, mo2'. rewrite Efs. split; [exact Hx2| exact Hpre].
      * destruct (F12 rsp1 mo1' evs Hst) as (rsp2 & mo2' & Hst2 & HM). right. exists rsp2, mo2', evs. split; [exact Hst2|].
        pose proof (LEAF rsp1 mo1' rsp2 mo2' evs Hst Hst2 HM) as L.
        split; [exists tr0; exact (proj1 (L tr0) Hne)| exact (proj1 (t_emit_eq evs _ _ L tr) Hem)].
    + intros [(code & mo2' & Hx & Hpre)|(rsp2 & mo2' & evs & Hst & (tr0 & Hne) & Hem)].
      * destruct (X21 code mo2' Hx) as (mo1' & Hx1 & Efs). left. exists code, mo1'. rewrite Efs. split; [exact Hx1| exact Hpre].
      * destruct (F21 rsp2 mo2' evs Hst) as (rsp1 & mo1' & Hst1 & HM). right. exists rsp1, mo1', evs. split; [exact Hst1|].
        pose proof (LEAF rsp1 mo1' rsp2 mo2' evs Hst1 Hst HM) as L.
        split; [exists tr0; exact (proj2 (L tr0) Hne)| exact (proj2 (t_emit_eq evs _ _ L tr) Hem)].
  - unfold msys, enode. cbn [sinv]. split; [intros Hn; exfalso; exact (NS1 Hn)|].
    intros rsp mo' evs _. destruct (dec1 rsp); cbn [sinv]; exact I.
  - unfold msys, enode. cbn [sinv]. split; [intros Hn; exfalso; exact (NS2 Hn)|].
    intros rsp mo' evs _. destruct (dec2 rsp); cbn [sinv]; exact I.
Qed.

(** *** the consequence: sinv of both sides, from an SJ at a pair of related states *)

Lemma SJ_sinv1 {A B} (R : relT) (m1 : M S1 A) (m2 : M S2 B) (Q : A -> B -> relT) s1 mo1 s2 mo2
      (K1 : A -> S1 -> Model -> TSet) (K2 : B -> S2 -> Model -> TSet) :
  SJ R m1 m2 Q -> R s1 mo1 s2 mo2 ->
  tglob step1 Phi1 (m1 s1) mo1 -> tglob step2 Phi2 (m2 s2) mo2 ->
  (forall tr, ~ tstuck step1 (m1 s1) mo1 tr) -> (forall tr, ~ tstuck step2 (m2 s2) mo2 tr) ->
  KOK step1 (m1 s1) mo1 K1 -> KOK step2 (m2 s2) mo2 K2 ->
  (forall tr1 a s1' mo1' tr2 b s2' mo2',
     tpath step1 (m1 s1) mo1 tr1 (Ok (a, s1')) mo1' -> tpath step2 (m2 s2) mo2 tr2 (Ok (b, s2')) mo2' ->
     Q a b s1' mo1' s2' mo2' -> t_eq (K1 a s1' mo1') (K2 b s2' mo2')) ->
  sinv step1 exit1 silent (m1 s1) mo1 (kexc K1) /\ sinv step2 exit2 silent (m2 s2) mo2 (kexc K2).
Proof.
  intros [_ Hx] HR G1 G2 P1 P2 O1 O2 KQ. destruct (Hx s1 mo1 s2 mo2 K1 K2 HR G1 G2 P1 P2 O1 O2 KQ) as (_ & H1 & H2).
  split; assumption.
Qed.

End Both.
