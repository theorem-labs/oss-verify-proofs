(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2/RtPfKitB.v from ZL2/RtPfKit.v, stage md5                                  *)
(** * ZL2.RtPfKitB — R1 piece (b) prog_free, route A4 (          s3): a two-sided judgment [PJ] that is A4's [rsim]
      (ZL2.RtPairSim) plus "prog_free carries over from side 1 to side 2", with the laws A4's proof (ZL2.RtPairADrv)
      is written in, so that RtPairADrv re-runs under it (       's RtSinvKit pattern).                ,            
      NEW.  At               ImplJA r1 prog_free (a step or an exit at non-silent nodes only).

    [PX R m1 m2]: from [R]-related states, with both trees under their [tglob], if side 1 (the plain program) is
    prog_free and has no cut ([tcut]: a refusal, which the top's budget lemma excludes), then side 2 (the ASan
    program) is prog_free.  [PJ := rsim /\ PX].
    The laws: the structural ones; [PJ_bind] (rsim's side-2-to-side-1 half gives each side-2 leaf a side-1 partner,
    the no-cut premise excludes the other case); [PJ_silent] (side 2's tree is all memory requests, so prog_free holds
    of it whatever side 1 does); [PJ_node] (an observable node: rsim_node's premise gives side 2 a step wherever side
    1 has one, and an exit wherever side 1 exits); [PJ_pick]; [PJ_loop]. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim Asan.ZL2.RtPairMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.

(* ------------------------------------------------------------------------- *)
(* 1. One tree                                                               *)
(* ------------------------------------------------------------------------- *)

Section OneTree.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.

Lemma pf_bind_l : forall {R1 R2} (t : itree node R1) (h : R1 -> itree node R2) mo,
  prog_free step nexit silent (bind node t h) mo -> prog_free step nexit silent t mo.
Proof.
  intros R1 R2 t. induction t as [r|n k IH|k IH]; intros h mo H; cbn [bind prog_free] in H |- *.
  - exact I.
  - destruct H as (Hex & Hk). split; [exact Hex|]. intros rsp mo' evs Hst. exact (IH rsp h mo' (Hk rsp mo' evs Hst)).
  - intros bs. exact (IH bs h mo (H bs)).
Qed.

Lemma pf_bind_r : forall {R1 R2} (t : itree node R1) (h : R1 -> itree node R2) mo tr r mo1,
  prog_free step nexit silent (bind node t h) mo -> tpath step t mo tr r mo1 -> prog_free step nexit silent (h r) mo1.
Proof.
  intros R1 R2 t. induction t as [r0|n k IH|k IH]; intros h mo tr r mo1 H Hp; cbn [bind prog_free tpath] in H, Hp.
  - destruct Hp as (-> & -> & ->). exact H.
  - destruct Hp as (rsp & m1 & evs & tr' & Hst & Hp & ->). destruct H as (_ & Hk).
    exact (IH rsp h m1 tr' r mo1 (Hk rsp m1 evs Hst) Hp).
  - destruct Hp as (bs & Hp). exact (IH bs h mo tr r mo1 (H bs) Hp).
Qed.

Lemma pf_bind_intro : forall {R1 R2} (t : itree node R1) (h : R1 -> itree node R2) mo,
  prog_free step nexit silent t mo ->
  (forall tr r mo1, tpath step t mo tr r mo1 -> prog_free step nexit silent (h r) mo1) ->
  prog_free step nexit silent (bind node t h) mo.
Proof.
  intros R1 R2 t. induction t as [r0|n k IH|k IH]; intros h mo H Hh; cbn [bind prog_free] in H |- *.
  - apply (Hh [] r0 mo). cbn. auto.
  - destruct H as (Hex & Hk). split; [exact Hex|]. intros rsp mo' evs Hst. apply IH; [exact (Hk rsp mo' evs Hst)|].
    intros tr r mo1 Hp. apply (Hh (evs ++ tr) r mo1). cbn [tpath]. exists rsp, mo', evs, tr. auto.
  - intros bs. apply IH; [exact (H bs)|]. intros tr r mo1 Hp. apply (Hh tr r mo1). cbn [tpath]. exists bs. exact Hp.
Qed.

(** a tree of memory requests only is prog_free when the memory requests are silent *)
Lemma pf_of_memtree : (forall n, mem_node n -> silent n) ->
  forall {R} (t : itree node R) mo, memtree t -> prog_free step nexit silent t mo.
Proof.
  intros SM R t. induction t as [r|n k IH|k IH]; intros mo Hm; cbn [prog_free memtree] in *.
  - exact I.
  - destruct Hm as [Hn Hk]. split; [intros Hns; exfalso; exact (Hns (SM n Hn))|].
    intros rsp mo' evs _. apply IH. apply Hk.
  - intros bs. apply IH. apply Hm.
Qed.
End OneTree.

(* ------------------------------------------------------------------------- *)
(* 2. The judgment                                                           *)
(* ------------------------------------------------------------------------- *)

Section Both.
Context {S1 S2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (exit1 exit2 : node -> Model -> word -> Model -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Variable silent : node -> Prop.

Local Notation relT := (S1 -> Model -> S2 -> Model -> Prop).
Local Notation rsimB := (rsim step1 step2 exit1 exit2 Phi1 Phi2).
Local Notation pf1 := (prog_free step1 exit1 silent).
Local Notation pf2 := (prog_free step2 exit2 silent).

Definition PX {A B} (R : relT) (m1 : M S1 A) (m2 : M S2 B) : Prop :=
  forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 ->
    tglob step1 Phi1 (m1 s1) mo1 -> tglob step2 Phi2 (m2 s2) mo2 ->
    pf1 (m1 s1) mo1 -> (forall tr, ~ tcut step1 (m1 s1) mo1 tr) -> pf2 (m2 s2) mo2.

Definition PJ {A B} (R : relT) (m1 : M S1 A) (m2 : M S2 B) (Q : A -> B -> relT) : Prop :=
  rsimB R m1 m2 Q /\ PX R m1 m2.

Lemma PJ_conseq {A B} (R R' : relT) (m1 : M S1 A) (m2 : M S2 B) (Q Q' : A -> B -> relT) :
  PJ R m1 m2 Q -> (forall s1 mo1 s2 mo2, R' s1 mo1 s2 mo2 -> R s1 mo1 s2 mo2) ->
  (forall a b s1 mo1 s2 mo2, Q a b s1 mo1 s2 mo2 -> Q' a b s1 mo1 s2 mo2) -> PJ R' m1 m2 Q'.
Proof.
  intros [Hr Hx] HR HQ. split; [eapply rsim_conseq; eauto|].
  intros s1 mo1 s2 mo2 HR'. exact (Hx s1 mo1 s2 mo2 (HR _ _ _ _ HR')).
Qed.

Lemma PJ_pre {A B} (R R' : relT) (m1 : M S1 A) (m2 : M S2 B) (Q : A -> B -> relT) :
  PJ R m1 m2 Q -> (forall s1 mo1 s2 mo2, R' s1 mo1 s2 mo2 -> R s1 mo1 s2 mo2) -> PJ R' m1 m2 Q.
Proof. intros H HR. eapply PJ_conseq; eauto. Qed.

Lemma PJ_post {A B} (R : relT) (m1 : M S1 A) (m2 : M S2 B) (Q Q' : A -> B -> relT) :
  PJ R m1 m2 Q -> (forall a b s1 mo1 s2 mo2, Q a b s1 mo1 s2 mo2 -> Q' a b s1 mo1 s2 mo2) -> PJ R m1 m2 Q'.
Proof. intros H HQ. eapply PJ_conseq; eauto. Qed.

Lemma PJ_ret {A B} (R : relT) (a : A) (b : B) (Q : A -> B -> relT) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> Q a b s1 mo1 s2 mo2) -> PJ R (mret a) (mret b) Q.
Proof. intros H. split; [apply rsim_ret; exact H|]. intros s1 mo1 s2 mo2 _ _ _ _ _. exact I. Qed.

Lemma PJ_munr {A B} (R : relT) (Q : A -> B -> relT) : PJ R (munr (A:=A)) (munr (A:=B)) Q.
Proof. split; [apply rsim_munr|]. intros s1 mo1 s2 mo2 _ _ _ _ _. exact I. Qed.

Lemma PJ_false {A B} (m1 : M S1 A) (m2 : M S2 B) Q : PJ (fun _ _ _ _ => False) m1 m2 Q.
Proof. split; [apply rsim_false| intros s1 mo1 s2 mo2 []]. Qed.

Lemma PJ_pure {A B} (R : relT) (phi : Prop) (m1 : M S1 A) (m2 : M S2 B) Q :
  (phi -> PJ R m1 m2 Q) -> PJ (fun s1 mo1 s2 mo2 => phi /\ R s1 mo1 s2 mo2) m1 m2 Q.
Proof.
  intros H. split; [apply rsim_pure; intros Hp; exact (proj1 (H Hp))|].
  intros s1 mo1 s2 mo2 [Hp HR]. exact (proj2 (H Hp) s1 mo1 s2 mo2 HR).
Qed.

Lemma PJ_exI {A B X} (R : X -> relT) (m1 : M S1 A) (m2 : M S2 B) Q :
  (forall x, PJ (R x) m1 m2 Q) -> PJ (fun s1 mo1 s2 mo2 => exists x, R x s1 mo1 s2 mo2) m1 m2 Q.
Proof.
  intros H. split; [apply rsim_exI; intros x; exact (proj1 (H x))|].
  intros s1 mo1 s2 mo2 [x HR]. exact (proj2 (H x) s1 mo1 s2 mo2 HR).
Qed.

Lemma PJ_if {A B} (b : bool) (R : relT) (m1 m1' : M S1 A) (m2 m2' : M S2 B) Q :
  (b = true -> PJ R m1 m2 Q) -> (b = false -> PJ R m1' m2' Q) ->
  PJ R (if b then m1 else m1') (if b then m2 else m2') Q.
Proof. intros H1 H2. destruct b; auto. Qed.

Lemma PJ_get (R : relT) :
  PJ R mget mget (fun a b s1 mo1 s2 mo2 => a = s1 /\ b = s2 /\ R s1 mo1 s2 mo2).
Proof. split; [apply rsim_get|]. intros s1 mo1 s2 mo2 _ _ _ _ _. exact I. Qed.

Lemma PJ_upd (R : relT) (Q : unit -> unit -> relT) (f1 : S1 -> S1) (f2 : S2 -> S2) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> Q tt tt (f1 s1) mo1 (f2 s2) mo2) -> PJ R (mupd f1) (mupd f2) Q.
Proof. intros H. split; [apply rsim_upd; exact H|]. intros s1 mo1 s2 mo2 _ _ _ _ _. exact I. Qed.

Lemma PJ_pick (R : relT) (n : Z) :
  PJ R (mpick n) (mpick n) (fun a b s1 mo1 s2 mo2 => a = b /\ R s1 mo1 s2 mo2).
Proof. split; [apply rsim_pick|]. intros s1 mo1 s2 mo2 _ _ _ _ _. cbn. intros bs. exact I. Qed.

(** *** bind *)

Lemma PJ_bind {A B A' B'} (R : relT) (m1 : M S1 A) (m2 : M S2 B) (Q1 : A -> B -> relT)
      (k1 : A -> M S1 A') (k2 : B -> M S2 B') (Q : A' -> B' -> relT) :
  PJ R m1 m2 Q1 -> (forall a b, PJ (Q1 a b) (k1 a) (k2 b) Q) -> PJ R (mbind m1 k1) (mbind m2 k2) Q.
Proof.
  intros [Hr Hx] Hk. split; [eapply rsim_bind; [exact Hr| intros a b; exact (proj1 (Hk a b))]|].
  intros s1 mo1 s2 mo2 HR G1 G2 P1 C1.
  pose (h1 := fun r : exc (A * S1) => match r with Unr => Ret Unr | Ok p => k1 (fst p) (snd p) end).
  pose (h2 := fun r : exc (B * S2) => match r with Unr => Ret Unr | Ok p => k2 (fst p) (snd p) end).
  change (mbind m1 k1 s1) with (bind node (m1 s1) h1) in G1, P1, C1.
  change (mbind m2 k2 s2) with (bind node (m2 s2) h2) in G2 |- *.
  pose proof (tglob_bind_l step1 Phi1 (m1 s1) h1 mo1 G1) as G1'.
  pose proof (tglob_bind_l step2 Phi2 (m2 s2) h2 mo2 G2) as G2'.
  pose proof (pf_bind_l step1 exit1 silent (m1 s1) h1 mo1 P1) as P1'.
  assert (C1' : forall tr, ~ tcut step1 (m1 s1) mo1 tr).
  { intros tr Hc. apply (C1 tr). change (bind node (m1 s1) h1) with (ebind (m1 s1) (fun p => k1 (fst p) (snd p))).
    apply tcut_ebind_l. exact Hc. }
  apply pf_bind_intro; [exact (Hx s1 mo1 s2 mo2 HR G1' G2' P1' C1')|].
  intros tr r mo2' Hp2. destruct r as [|[b s2']]; [exact I|].
  destruct Hr as [_ H21]. destruct (H21 s2 mo2 s1 mo1 HR G2' G1') as [HP21 _].
  destruct (HP21 tr (Ok (b, s2')) mo2' Hp2) as [(r1 & mo1' & Hp1 & HRes)|Hc]; [| exfalso; exact (C1' tr Hc)].
  destruct r1 as [|[a s1']]; [destruct HRes|]. cbv [RES flQ fl] in HRes.
  apply (proj2 (Hk a b) s1' mo1' s2' mo2' HRes).
  - exact (tglob_bind_r step1 Phi1 (m1 s1) h1 mo1 tr (Ok (a, s1')) mo1' G1 Hp1).
  - exact (tglob_bind_r step2 Phi2 (m2 s2) h2 mo2 tr (Ok (b, s2')) mo2' G2 Hp2).
  - exact (pf_bind_r step1 exit1 silent (m1 s1) h1 mo1 tr (Ok (a, s1')) mo1' P1 Hp1).
  - intros tr2 Hc. apply (C1 (tr ++ tr2)).
    change (bind node (m1 s1) h1) with (ebind (m1 s1) (fun p => k1 (fst p) (snd p))).
    exact (tcut_ebind_r step1 (m1 s1) (fun p => k1 (fst p) (snd p)) mo1 tr (a, s1') mo1' tr2 Hp1 Hc).
Qed.

Lemma PJ_bind_eq {A A' B'} (R : relT) (m1 : M S1 A) (m2 : M S2 A) (R1 : A -> relT)
      (k1 : A -> M S1 A') (k2 : A -> M S2 B') (Q : A' -> B' -> relT) :
  PJ R m1 m2 (fun a b s1 mo1 s2 mo2 => a = b /\ R1 a s1 mo1 s2 mo2) ->
  (forall a, PJ (R1 a) (k1 a) (k2 a) Q) -> PJ R (mbind m1 k1) (mbind m2 k2) Q.
Proof.
  intros H Hk. eapply PJ_bind; [exact H|]. intros a b.
  apply (PJ_pure (R1 a) (a = b)). intros <-. exact (Hk a).
Qed.

(** *** the allocator calls: side 2's tree is all memory requests *)

Lemma PJ_silent {A B} (R : relT) (m1 : M S1 A) (m2 : M S2 B) (Q : A -> B -> relT) :
  (forall n, mem_node n -> silent n) -> (forall s2, memtree (m2 s2)) ->
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> tglob step1 Phi1 (m1 s1) mo1 -> tglob step2 Phi2 (m2 s2) mo2 ->
     exists P1 P2, STOT step1 exit1 (m1 s1) mo1 P1
               /\ STOT step2 exit2 (m2 s2) mo2 P2
               /\ forall a s1' mo1' b s2' mo2', P1 a s1' mo1' -> P2 b s2' mo2' -> Q a b s1' mo1' s2' mo2') ->
  PJ R m1 m2 Q.
Proof.
  intros SM MT H. split; [apply rsim_silent; exact H|].
  intros s1 mo1 s2 mo2 _ _ _ _ _. exact (pf_of_memtree step2 exit2 silent SM (m2 s2) mo2 (MT s2)).
Qed.

(** *** an observable node: rsim_node's premise carries a step (and an exit) from side 1 to side 2 *)

Lemma PJ_node {A B} (n1 n2 : node) (dec1 : resp -> option A) (dec2 : resp -> option B) (R : relT)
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
  PJ R (msys n1 dec1) (msys n2 dec2) Q.
Proof.
  intros N1 N2 H. split; [apply rsim_node; exact H|].
  intros s1 mo1 s2 mo2 HR G1 G2 P1 _. unfold msys, enode in *. cbn [prog_free tglob] in *.
  destruct G1 as [Ph1 _]. destruct G2 as [Ph2 _]. destruct P1 as [Hp1 _].
  destruct (H s1 mo1 s2 mo2 HR Ph1 Ph2) as (A1 & _ & A3 & _).
  split.
  - intros _. destruct (Hp1 N1) as [(rsp1 & mo1' & evs & Hst)|(code & mo1' & Hx)].
    + left. destruct (A1 rsp1 mo1' evs Hst) as (rsp2 & mo2' & Hst2 & _). exists rsp2, mo2', evs. exact Hst2.
    + right. destruct (A3 code mo1' Hx) as (mo2' & Hx2 & _). exists code, mo2'. exact Hx2.
  - intros rsp mo' evs _. destruct (dec2 rsp); cbn; exact I.
Qed.

(** *** loops *)

Lemma PJ_loop {X Y A B} (I : X -> Y -> relT) (Q : A -> B -> relT)
      (body1 : X -> M S1 (X + A)) (body2 : Y -> M S2 (Y + B)) :
  (forall x y, PJ (I x y) (body1 x) (body2 y)
     (fun r r' s1 mo1 s2 mo2 => match r, r' with
                                | inl x', inl y' => I x' y' s1 mo1 s2 mo2
                                | inr a, inr b => Q a b s1 mo1 s2 mo2
                                | _, _ => False
                                end)) ->
  forall fuel x y, PJ (I x y) (mloop fuel body1 x) (mloop fuel body2 y) Q.
Proof.
  intros Hb fuel. induction fuel as [|fuel IH]; intros x y; cbn [mloop].
  - apply PJ_munr.
  - eapply PJ_bind; [exact (Hb x y)|]. intros [x'|a] [y'|b]; cbv beta iota.
    + apply IH.
    + eapply PJ_pre; [apply PJ_false| intros ? ? ? ? []].
    + eapply PJ_pre; [apply PJ_false| intros ? ? ? ? []].
    + apply PJ_ret. intros s1 mo1 s2 mo2 H. exact H.
Qed.
End Both.
