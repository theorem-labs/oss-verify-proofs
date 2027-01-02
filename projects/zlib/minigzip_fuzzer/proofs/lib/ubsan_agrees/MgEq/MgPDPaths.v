(** * MgEq.MgPDPaths — word-following paths whose every step meets a node fact, with errno words (       , 2026-11-03;
    S4, gzio's GzEq/PDPaths l.25-100)

    [wpathP P] is MgEq/MgEqStmt's [wpathE] with [P n mo] asked at every node.  GzEq/PDPaths' generic part, word for word
    but for the letter ([rmatch n mo rsp (hd None w)] for [refused n mo rsp = hd false w]) and [wpathE] for [wpath]:
    - [wpathP_wpathE]: such a path is a word-following path;
    - [wpathP_ebind_inv] / [wpathE_ebind]: a path of a bind ending in [Ok] splits at the first leaf, and two paths
      compose;
    - [twfW_wpathP]: [twfW]'s post holds at the end of every [Pn ne] path.
    PDPaths' plain-malloc part ([g_malloc_pn], over gzio's PDMalloc) is not ported: minigzip's malloc facts are S5's. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgNodesMF MgPDW.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section WP.
Variable P : node -> Model -> Prop.

Fixpoint wpathP {R} (t : itree node R) (mo : Model) (w : rword) (tr : list event) (r : R) (mo' : Model)
    (w' : rword) : Prop :=
  match t with
  | Ret r0 => r0 = r /\ mo' = mo /\ tr = [] /\ w' = w
  | Vis n k =>
      P n mo /\
      exists rsp mo1 evs tr', nstep n mo rsp mo1 evs /\ tr = evs ++ tr' /\
        (if fs_refusable n mo then rmatch n mo rsp (hd None w) /\ wpathP (k rsp) mo1 (tl w) tr' r mo' w'
         else wpathP (k rsp) mo1 w tr' r mo' w')
  | Pick k => exists bs, wpathP (k bs) mo w tr r mo' w'
  end.

Lemma wpathP_wpathE : forall {R} (t : itree node R) mo w tr r mo' w',
  wpathP t mo w tr r mo' w' -> wpathE t mo w tr r mo' w'.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo w tr r mo' w' H; cbn in H |- *.
  - exact H.
  - destruct H as (_ & rsp & mo1 & evs & tr' & Hst & -> & Hk). exists rsp, mo1, evs, tr'.
    split; [exact Hst|]. split; [reflexivity|].
    destruct (fs_refusable n mo); [destruct Hk as [Hb Hk]; split; [exact Hb| exact (IH _ _ _ _ _ _ _ Hk)]| exact (IH _ _ _ _ _ _ _ Hk)].
  - destruct H as [bs H]. exists bs. exact (IH _ _ _ _ _ _ _ H).
Qed.

Lemma wpathP_ebind_inv : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) mo w tr b mo' w',
  wpathP (ebind t f) mo w tr (Ok b) mo' w' ->
  exists a mo1 w1 tr1 tr2, wpathP t mo w tr1 (Ok a) mo1 w1 /\ wpathP (f a) mo1 w1 tr2 (Ok b) mo' w' /\ tr = tr1 ++ tr2.
Proof.
  intros A B t. induction t as [r0|n k IH|k IH]; intros f mo w tr b mo' w' H.
  - destruct r0 as [|a]; cbn in H.
    + destruct H as [E _]. discriminate E.
    + exists a, mo, w, [], tr. split; [cbn; auto|]. split; [exact H| reflexivity].
  - cbn in H. destruct H as (HP & rsp & mo1 & evs & tr' & Hst & -> & Hk).
    destruct (fs_refusable n mo) eqn:Er.
    + destruct Hk as [Hb Hk]. destruct (IH rsp f mo1 (tl w) tr' b mo' w' Hk) as (a & mo2 & w2 & tr1 & tr2 & H1 & H2 & ->).
      exists a, mo2, w2, (evs ++ tr1), tr2. split; [|split; [exact H2| apply app_assoc]].
      cbn. split; [exact HP|]. exists rsp, mo1, evs, tr1. split; [exact Hst|]. split; [reflexivity|]. rewrite Er. auto.
    + destruct (IH rsp f mo1 w tr' b mo' w' Hk) as (a & mo2 & w2 & tr1 & tr2 & H1 & H2 & ->).
      exists a, mo2, w2, (evs ++ tr1), tr2. split; [|split; [exact H2| apply app_assoc]].
      cbn. split; [exact HP|]. exists rsp, mo1, evs, tr1. split; [exact Hst|]. split; [reflexivity|]. rewrite Er. exact H1.
  - cbn in H. destruct H as [bs H]. destruct (IH bs f mo w tr b mo' w' H) as (a & mo1 & w1 & tr1 & tr2 & H1 & H2 & ->).
    exists a, mo1, w1, tr1, tr2. split; [cbn; exists bs; exact H1|]. split; [exact H2| reflexivity].
Qed.

End WP.

Lemma wpathE_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) mo w tr1 a mo1 w1 tr2 b mo' w',
  wpathE t mo w tr1 (Ok a) mo1 w1 -> wpathE (f a) mo1 w1 tr2 (Ok b) mo' w' ->
  wpathE (ebind t f) mo w (tr1 ++ tr2) (Ok b) mo' w'.
Proof.
  intros A B t. induction t as [r0|n k IH|k IH]; intros f mo w tr1 a mo1 w1 tr2 b mo' w' H1 H2; cbn in H1.
  - destruct H1 as (-> & -> & -> & ->). exact H2.
  - destruct H1 as (rsp & mo2 & evs & tr' & Hst & -> & Hk). cbn. exists rsp, mo2, evs, (tr' ++ tr2).
    split; [exact Hst|]. split; [symmetry; apply app_assoc|].
    destruct (fs_refusable n mo); [destruct Hk as [Hb Hk]; split; [exact Hb|]|]; eapply IH; eassumption.
  - destruct H1 as [bs H1]. cbn. exists bs. eapply IH; eassumption.
Qed.

(** [twfW]'s post holds at the end of every path whose steps are [stepW]'s. *)
Lemma twfW_wpathP : forall ne X {R} (t : itree node (exc R)) mo w tr0 Post tr r mo' w',
  twfW ne X t mo w tr0 Post -> wpathP (Pn ne) t mo w tr (Ok r) mo' w' -> Post r mo' w' (tr0 ++ tr).
Proof.
  intros ne X R t. induction t as [r0|n k IH|k IH]; intros mo w tr0 Post tr r mo' w' H Hp; cbn in H, Hp.
  - destruct Hp as (E & -> & -> & ->). rewrite app_nil_r. destruct r0 as [|a]; [discriminate E|]. injection E as ->. exact H.
  - destruct H as (_ & Hk). destruct Hp as (HP & rsp & mo1 & evs & tr' & Hst & -> & Hrest). rewrite app_assoc.
    destruct (fs_refusable n mo) eqn:Er.
    + destruct Hrest as [Hb Hrest]. eapply IH; [apply Hk|].
      * split; [exact HP|]. split; [exact Hst|]. unfold wbit. rewrite Er. exact Hb.
      * unfold wrest. rewrite Er. exact Hrest.
    + eapply IH; [apply Hk|].
      * split; [exact HP|]. split; [exact Hst|]. unfold wbit. rewrite Er. exact I.
      * unfold wrest. rewrite Er. exact Hrest.
  - destruct Hp as [bs Hp]. exact (IH bs mo w tr0 Post tr r mo' w' (H bs) Hp).
Qed.
