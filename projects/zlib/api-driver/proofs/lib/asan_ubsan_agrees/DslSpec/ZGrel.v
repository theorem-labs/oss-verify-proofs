(*           (Part D, unit E cell E1b part 1 "grel",                    ): two allocation oracles, one ghost.
   The oracle design (                ) runs each allocating zlib entry point under [hooksD req garb] for the walk's
   garb inside a contract proof and moves to the G0 model through SEQ / DEQ. hooksD's two garbs differ ONLY in the
   contents of a grant: the schedule, the tick, the block id and the log are the same. So the relation of the two runs
   is efl's [ModelRel.srel] at St := zghost (same final ghost, related results); this file adds what the zghost runs
   need: srel's bind / mono / run lemmas, hooksD's zalloc / zfree as srel atoms (the grant relation [AQD] = efl's
   InflateIeqHarness.AQ shape: same answer, any contents), and the lift: from the garb-side run, the other side's run
   and its [zliftD_G] P-logic atom with the SAME replay. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface ModelRel.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     MI_Inv MI_Cnt LB_Tables LB_Inv LB_Sum LB_StmtA LB_Raw LB_Logic LB_Alloc LB_Hist LB_PTarget.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslLogic DslPrimDFacts LiveD ZHooksD ZLiftFacts.
Import ListNotations.
Open Scope Z_scope.

(** ** srel over any state (efl ModelRel has [srel_ret] only) *)
Lemma mrel_mono : forall {A B} (Q Q' : A -> B -> Prop) (m1 : Prog.M A) (m2 : Prog.M B),
  (forall a b, Q a b -> Q' a b) -> ModelRel.mrel Q m1 m2 -> ModelRel.mrel Q' m1 m2.
Proof.
  intros A B Q Q' m1. induction m1 as [a|bs k IH|c|k IH]; intros m2 HQ H; destruct m2; cbn in *; try contradiction.
  - apply HQ. exact H.
  - destruct H as [-> H]. split; [reflexivity | apply IH; assumption].
  - exact H.
  - intros b. apply IH; [exact HQ | apply H].
Qed.

Lemma mrel_bind : forall {A B C D} (Q : A -> B -> Prop) (R : C -> D -> Prop) (m1 : Prog.M A) (m2 : Prog.M B)
    (f1 : A -> Prog.M C) (f2 : B -> Prog.M D),
  ModelRel.mrel Q m1 m2 -> (forall a b, Q a b -> ModelRel.mrel R (f1 a) (f2 b)) ->
  ModelRel.mrel R (Prog.mbind m1 f1) (Prog.mbind m2 f2).
Proof.
  intros A B C D Q R m1. induction m1 as [a|bs k IH|c|k IH]; intros m2 f1 f2 H Hf; destruct m2; cbn in *; try contradiction.
  - apply Hf. exact H.
  - destruct H as [-> H]. split; [reflexivity | apply IH; assumption].
  - exact H.
  - intros b. apply IH; [apply H | exact Hf].
Qed.

Lemma srel_mono : forall {St A B} (R R' : A -> B -> Prop) (m1 : SM St A) (m2 : SM St B),
  (forall a b, R a b -> R' a b) -> ModelRel.srel R m1 m2 -> ModelRel.srel R' m1 m2.
Proof.
  intros St A B R R' m1 m2 HR H s. apply (mrel_mono (ModelRel.st_rel R)); [| exact (H s)].
  intros [a sa] [b sb] [Hab E]. split; [apply HR; exact Hab | exact E].
Qed.

Lemma srel_bind : forall {St A B C D} (Q : A -> B -> Prop) (R : C -> D -> Prop) (m1 : SM St A) (m2 : SM St B)
    (f1 : A -> SM St C) (f2 : B -> SM St D),
  ModelRel.srel Q m1 m2 -> (forall a b, Q a b -> ModelRel.srel R (f1 a) (f2 b)) -> ModelRel.srel R (sbind m1 f1) (sbind m2 f2).
Proof.
  intros St A B C D Q R m1 m2 f1 f2 H Hf s. unfold sbind.
  apply (mrel_bind (ModelRel.st_rel Q)); [exact (H s)|].
  intros [a sa] [b sb] [Hab E]. cbn in E |- *. subst sb. apply Hf. exact Hab.
Qed.

(** a run of one side gives the other side's run, to the same state *)
Lemma srel_MRet : forall {St A B} (R : A -> B -> Prop) (m1 : SM St A) (m2 : SM St B) (s s' : St) (a : A),
  ModelRel.srel R m1 m2 -> m1 s = Prog.MRet (a, s') -> exists b, m2 s = Prog.MRet (b, s') /\ R a b.
Proof.
  intros St A B R m1 m2 s s' a H E. specialize (H s). rewrite E in H. cbn in H.
  destruct (m2 s) as [[b sb]| | |]; cbn in H; try contradiction.
  destruct H as [Hab Es]. cbn in Es. subst sb. exists b. split; [reflexivity | exact Hab].
Qed.

(** ** hooksD's atoms *)
(** the grant relation: both granted (same block id, contents free) or both denied *)
Definition AQD (r1 r2 : option (Prog.blk * (Z -> Z))) : Prop :=
  match r1, r2 with
  | Some (b1, _), Some (b2, _) => b2 = b1
  | None, None => True
  | _, _ => False
  end.

Lemma srel_zalloc_hooksD : forall (req g1 g2 : Z -> Z -> Z) items size,
  ModelRel.srel AQD (zalloc (hooksD req g1) items size) (zalloc (hooksD req g2) items size).
Proof.
  intros req g1 g2 items size s. unfold hooksD. cbn [zalloc].
  match goal with |- context [if ?c then _ else _] => destruct c end; cbn; split; reflexivity || exact I.
Qed.

(** the grant itself: the contents are the oracle's at the tick, on each side *)
Lemma srel_zalloc_hooksD_g : forall (req g1 g2 : Z -> Z -> Z) items size,
  ModelRel.srel (fun r1 r2 => match r1, r2 with
                              | Some (b1, h1), Some (b2, h2) => b2 = b1 /\ exists i, h1 = g1 i /\ h2 = g2 i
                              | None, None => True
                              | _, _ => False
                              end)
    (zalloc (hooksD req g1) items size) (zalloc (hooksD req g2) items size).
Proof.
  intros req g1 g2 items size s. unfold hooksD. cbn [zalloc].
  match goal with |- context [if ?c then _ else _] => destruct c end; cbn; split; try reflexivity; try exact I.
  split; [reflexivity | exists (zg_tick s); split; reflexivity].
Qed.

Lemma srel_zfree_hooksD : forall (req g1 g2 : Z -> Z -> Z) b,
  ModelRel.srel eq (zfree (hooksD req g1) b) (zfree (hooksD req g2) b).
Proof. intros req g1 g2 b s. cbn. split; reflexivity. Qed.

(** ** the lift: the other oracle's run, and its P-logic atom with the same replay *)
Theorem zliftD_G_srel : forall {A B} X d0 (req g1 g2 : Z -> Z -> Z)
    (m1 : zhooks zghost -> SM zghost A) (m2 : zhooks zghost -> SM zghost B) (R : A -> B -> Prop) (a : A) (g : zghost),
  ModelRel.srel R (m1 (hooksD req g1)) (m2 (hooksD req g2)) ->
  m1 (hooksD req g1) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = Prog.MRet (a, g) ->
  Forall req_okP (zg_log g) ->
  exists b, R a b
    /\ m2 (hooksD req g2) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = Prog.MRet (b, g)
    /\ dspecP (atG X d0) (zliftD raw_malloc raw_free req g2 m2)
              (fun b' d s mo => b' = b /\ (exists ps, length ps = nZA (zg_log g) /\ d = zapply (rev (zg_log g)) ps (zg_tick g) d0)
                                /\ GI (dheld d ++ X) s mo).
Proof.
  intros A B X d0 req g1 g2 m1 m2 R a g H E Hok.
  destruct (srel_MRet R _ _ _ _ a H E) as (b & Eb & Hab).
  exists b. split; [exact Hab|]. split; [exact Eb|]. apply (zliftD_G X d0 req g2 m2 b g Eb Hok).
Qed.
