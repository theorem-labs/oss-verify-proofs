(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts ZLiftSFacts SpineTall.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
Definition zexit_shape (d d' : DS) : Prop :=
  d' = sd_alloc_n (sd_t (sd_blocks d (d_blocks d'))
                        (zt_set_errno (zt_set_sys (d_t d) (zt_sys (d_t d'))) (zt_errno (d_t d'))))
                  (d_alloc_n d').

 
Definition implMD_tallP_stmt : Prop :=
  forall (segs : list Segment) {A} (m : MD PState bptr zt zobj A) (d : DS) (s : PState) (K : A -> DS -> PState -> Prop)
         (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
    implM segs (m d) s Q ms -> dspecT (fun d' s' => d' = d /\ s' = s) m K ->
    implM segs (m d) s (fun r s' ms' => Q r s' ms' /\ K (fst r) (snd r) s') ms.

 
Definition replayD_exit_stmt : Prop :=
  forall (l : list zev) (d0 : DS) (s0 : PState),
    dspecT (fun d s => d = d0 /\ s = s0) (replayD raw_malloc raw_free l)
      (fun _ d s => (exists ps, length ps = nZA l /\ d = sd_blocks d0 (rapply l ps (d_blocks d0))) /\ ps_so s = ps_so s0).

 
Definition zliftS_exit_stmt : Prop :=
  forall {A} (garb : Z -> Z -> Z) (m : gzhooks zgS -> SM zgS A) (d0 : DS) (a : A) (g : zgS) (s0 : PState),
    m (hooksS garb) (gs0 d0) = Prog.MRet (a, g) ->
    dspecT (fun d s => d = d0 /\ s = s0) (@zliftS PState bptr raw_malloc raw_free A garb m)
      (fun a' d s => a' = a /\ (exists ps, length ps = nZA (gs_log g) /\ d = zapplyS (rev (gs_log g)) ps g d0)
                     /\ ps_so s = ps_so s0).

 
Definition zliftS_exit_implM_stmt : Prop :=
  forall (segs : list Segment) {A} (garb : Z -> Z -> Z) (m : gzhooks zgS -> SM zgS A) (d0 : DS) (a : A) (g : zgS)
         (s0 : PState) (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
    m (hooksS garb) (gs0 d0) = Prog.MRet (a, g) ->
    implM segs (@zliftS PState bptr raw_malloc raw_free A garb m d0) s0 Q ms ->
    implM segs (@zliftS PState bptr raw_malloc raw_free A garb m d0) s0
      (fun r s' ms' => Q r s' ms' /\ fst r = a /\ zexit_shape d0 (snd r) /\ d_alloc_n (snd r) = gs_tick g
                       /\ ps_so s' = ps_so s0) ms.

 
 
 
#[local] Abbreviation MP := (Monad.M PState).

Lemma implMD_tallP : implMD_tallP_stmt.
Proof.
  intros segs A m d s K Q ms Hm HT. unfold implM in *.
  eapply impl_epost_mono; [eapply impl_tall; [exact Hm| exact (HT d s (conj eq_refl eq_refl))]|].
  intros [[a d'] s'] ms' [HQ HK]. cbn in *. auto.
Qed.

 
Definition SO {A} (s : PState) : A * PState -> Prop := fun p => ps_so (snd p) = ps_so s.

Lemma so_mbind : forall {A B} (m : MP A) (f : A -> MP B) (s : PState),
  tall (SO s) (m s) -> (forall a s', ps_so s' = ps_so s -> tall (SO s') (f a s')) -> tall (SO s) (Monad.mbind m f s).
Proof.
  intros A B m f s Hm Hf. unfold Monad.mbind. eapply tall_ebind; [exact Hm|].
  intros [a s'] E. unfold SO in E. cbn [fst snd] in E |- *. eapply tall_mono; [apply (Hf a s' E)|].
  intros [b s''] H. unfold SO in *. cbn [fst snd] in *. congruence.
Qed.
Lemma so_mret : forall {A} (a : A) (s : PState), tall (SO s) (Monad.mret a s).
Proof. intros A a s. reflexivity. Qed.
Lemma so_mget : forall (s : PState), tall (SO s) (Monad.mget s).
Proof. intros s. reflexivity. Qed.
Lemma so_munr : forall {A} (s : PState), tall (SO (A:=A) s) (Monad.munr s).
Proof. intros A s. exact I. Qed.
Lemma so_msys : forall {A} n (dec : resp -> option A) (s : PState), tall (SO s) (Monad.msys n dec s).
Proof. intros A n dec s. unfold Monad.msys, enode. cbn. intros rsp. destruct (dec rsp); cbn; [reflexivity| exact I]. Qed.
Lemma so_mupd_brk : forall r (s : PState), tall (SO s) (Monad.mupd (set_brk_ps r) s).
Proof. intros r s. reflexivity. Qed.
Lemma so_mupd_m : forall v (s : PState), tall (SO s) (Monad.mupd (set_m v) s).
Proof. intros v s. reflexivity. Qed.

Ltac so_step :=
  first [ apply so_mret | apply so_mget | apply so_msys | apply so_mupd_brk | apply so_mupd_m | apply so_munr
        | (apply so_mbind; [| let a := fresh "a" in let s' := fresh "s" in let E := fresh "E" in intros a s' E])
        | match goal with |- context [if ?b then _ else _] => destruct b end
        | match goal with |- tall _ ((match ?x with _ => _ end) _) => destruct x end ].

Lemma ev_step_so : forall atop e (s : PState), tall (SO s) (ev_step atop e s).
Proof. intros atop e s. destruct e; cbn [ev_step]; repeat so_step. Qed.

Lemma membed_so : forall {R} atop (t : stree Malloc.ev Z R) (s : PState), tall (SO s) (membed atop t s).
Proof.
  intros R atop t. induction t as [r|e k IH]; intros s; cbn [membed]; [apply so_mret|].
  apply so_mbind; [apply ev_step_so| intros z s' _; apply IH].
Qed.

Lemma raw_malloc_so : forall n (s : PState), tall (SO s) (raw_malloc n s).
Proof.
  intros n s. unfold raw_malloc. apply so_mbind; [apply so_mget|]. intros s1 s1' _.
  apply so_mbind; [apply membed_so|]. intros [st' p] s2 _. apply so_mbind; [apply so_mupd_m|]. intros [] s3 _. apply so_mret.
Qed.

Lemma raw_free_so : forall p (s : PState), tall (SO s) (raw_free p s).
Proof.
  intros p s. unfold raw_free. apply so_mbind; [apply so_mget|]. intros s1 s1' _.
  apply so_mbind; [apply membed_so|]. intros st' s2 _. apply so_mupd_m.
Qed.

Lemma liftP_so : forall {A} (m : MP A) (d0 : DS) (s0 : PState), (forall s, tall (SO s) (m s)) ->
  dspecT (fun d s => d = d0 /\ s = s0) (liftP m) (fun _ d s => d = d0 /\ ps_so s = ps_so s0).
Proof.
  intros A m d0 s0 Hm d s [-> ->]. unfold liftP, Monad.mbind. eapply tall_ebind; [apply (Hm s0)|].
  intros [a s'] E. unfold SO in E. cbn [fst snd] in E. cbn. split; [reflexivity| exact E].
Qed.

 
Lemma replayD_exit : replayD_exit_stmt.
Proof.
  intros l. induction l as [|e l IH]; intros d0 s0.
  - intros d s [-> ->]. cbn. split; [exists []; split; [reflexivity| destruct d0; reflexivity]| reflexivity].
  - destruct e as [b req|tick|b].
    +  
      cbn [replayD].
      eapply (dspecT_bind _ _ _ (fun _ d s => d = d0 /\ ps_so s = ps_so s0)); [apply liftP_so; apply raw_malloc_so|].
      intros [p|]; [| apply unr_T].
      eapply (dspecT_bind _ _ _ (fun _ d s => d = sd_blocks d0 ((b, (p, req)) :: d_blocks d0) /\ ps_so s = ps_so s0)).
      { intros d s [-> E]. cbn. split; [reflexivity| exact E]. }
      intros [] d s [-> E].
      pose proof (IH (sd_blocks d0 ((b, (p, req)) :: d_blocks d0)) s _ s (conj eq_refl eq_refl)) as H.
      eapply tall_mono; [exact H|]. intros [[[] d'] s'] [(ps & L & ->) E']. cbn [fst snd] in *.
      split; [exists (p :: ps); split; [cbn [length nZA]; rewrite L; reflexivity| destruct d0; reflexivity]| congruence].
    +  
      cbn [replayD]. eapply dspecT_post; [apply IH|]. intros [] d s [(ps & L & ->) E].
      split; [exists ps; split; [exact L| reflexivity]| exact E].
    +  
      cbn [replayD].
      eapply (dspecT_bind _ _ _ (fun d' d s => d' = d0 /\ d = d0 /\ s = s0)).
      { intros d s [-> ->]. cbn. auto. }
      intros d'. apply dspecT_pointwise. intros d s (Ed' & -> & ->). subst d'.
      destruct (blk_lookup b (d_blocks d0)) as [[p n]|] eqn:LK.
      * eapply (dspecT_bind _ _ _ (fun _ d s => d = d0 /\ ps_so s = ps_so s0)); [apply liftP_so; apply raw_free_so|].
        intros [].
        eapply (dspecT_bind _ _ _ (fun _ d s => d = sd_blocks d0 (blk_remove b (d_blocks d0)) /\ ps_so s = ps_so s0)).
        { intros d s [-> E]. cbn. split; [reflexivity| exact E]. }
        intros [] d s [-> E].
        pose proof (IH (sd_blocks d0 (blk_remove b (d_blocks d0))) s _ s (conj eq_refl eq_refl)) as H.
        eapply tall_mono; [exact H|]. intros [[[] d'] s'] [(ps & L & ->) E']. cbn [fst snd] in *.
        split; [exists ps; split; [exact L| cbn [rapply]; rewrite LK; destruct d0; reflexivity]| congruence].
      * eapply dspecT_post; [apply IH|]. intros [] d s [(ps & L & ->) E].
        split; [exists ps; split; [exact L| cbn [rapply]; rewrite LK; reflexivity]| exact E].
Qed.

Lemma nZA_app : forall l1 l2, nZA (l1 ++ l2) = (nZA l1 + nZA l2)%nat.
Proof. induction l1 as [|e l1 IH]; intros l2; [reflexivity|]. destruct e; cbn [app nZA]; rewrite IH; reflexivity. Qed.
Lemma nZA_rev : forall l, nZA (rev l) = nZA l.
Proof.
  induction l as [|e l IH]; [reflexivity|]. cbn [rev]. rewrite nZA_app, IH. destruct e; cbn [nZA]; lia.
Qed.

 
Lemma zliftS_exit : zliftS_exit_stmt.
Proof.
  intros A garb m d0 a g s0 E.
  assert (Z0 : @zliftS PState bptr raw_malloc raw_free A garb m d0
               = (match m (hooksS garb) (gs0 d0) with
                  | Prog.MRet (a', g') =>
                      bindD (replayD raw_malloc raw_free (rev (gs_log g')))
                        (fun _ => bindD (modifyD (fun d => sd_alloc_n (sd_t d (zt_set_errno (zt_set_sys (d_t d) (gs_sys g'))
                                                                                 (gs_errno g'))) (gs_tick g')))
                                         (fun _ => retD a'))
                  | _ => unrD
                  end) d0) by reflexivity.
  intros d s [-> ->]. rewrite Z0, E. cbv iota.
  assert (H : dspecT (fun d s => d = d0 /\ s = s0)
                (bindD (replayD raw_malloc raw_free (rev (gs_log g)))
                   (fun _ => bindD (modifyD (fun d => sd_alloc_n (sd_t d (zt_set_errno (zt_set_sys (d_t d) (gs_sys g))
                                                                            (gs_errno g))) (gs_tick g)))
                                    (fun _ => retD a)))
                (fun a' d s => a' = a /\ (exists ps, length ps = nZA (gs_log g) /\ d = zapplyS (rev (gs_log g)) ps g d0)
                               /\ ps_so s = ps_so s0)).
  { eapply dspecT_bind; [apply replayD_exit|]. intros [] d s [(ps & L & ->) E2]. cbn.
    split; [reflexivity|]. split; [| exact E2]. exists ps. split; [rewrite <- nZA_rev; exact L| destruct d0; reflexivity]. }
  exact (H d0 s0 (conj eq_refl eq_refl)).
Qed.

Lemma zliftS_exit_implM : zliftS_exit_implM_stmt.
Proof.
  intros segs A garb m d0 a g s0 Q ms E H.
  pose proof (implMD_tallP segs _ (@zliftS PState bptr raw_malloc raw_free A garb m) d0 s0 _ Q ms H
                (zliftS_exit A garb m d0 a g s0 E)) as H2.
  eapply implM_mono; [exact H2|]. intros [a' d'] s' ms' [HQ (Ea & (ps & L & Ed) & Es)]. cbn [fst snd] in *. subst a' d'.
  split; [exact HQ|]. split; [reflexivity|]. split; [unfold zexit_shape; destruct d0; reflexivity|].
  split; [reflexivity| exact Es].
Qed.
