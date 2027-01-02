(** * DU/Zc/ZcLift: one zliftD from two (unit-d, ZC_U). compress2 / uncompress2's models are ONE zliftD of a program
    that calls deflateInit2_m / inflateInit2_m, then a pure loop, then deflateEnd_m / inflateEnd_m; their callee
    contracts are each stated as their own zliftD. [zliftD_seq] proves the whole from the two parts, given the ghost runs
    (the second part's log is the whole log's new events). Machine-free: implM over Lib/ITree's inductive trees, so
    bind is associative and a bind's continuation may be replaced pointwise ([impl_ebind_assoc_*], [impl_ebind_contP]);
    the D-state facts the seam needs ride on [leaves] (every leaf of a tree satisfies a predicate). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Exec ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState DslMonad ZHooksD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

(** ** Trees: leaves, a replaceable continuation, associativity *)
Section Leaves.
  Context {node : Type}.

  Fixpoint leaves {R} (P : R -> Prop) (t : itree node R) : Prop :=
    match t with
    | Ret r => P r
    | Vis _ k => forall rsp, leaves P (k rsp)
    end.

  (** a predicate on the Ok leaves (the unreachable leaf satisfies everything) *)
  Definition eP {A} (P : A -> Prop) (r : exc A) : Prop := match r with Unr => True | Ok a => P a end.

  Lemma leaves_true : forall {A} (t : itree node (exc A)), leaves (eP (fun _ => True)) t.
  Proof.
    intros A t. induction t as [r|n k IH]; cbn; [destruct r; exact I| exact IH].
  Qed.

  Lemma leaves_ebind : forall {A B} (P : A -> Prop) (Q : B -> Prop) (t : itree node (exc A)) (f : A -> itree node (exc B)),
    leaves (eP P) t -> (forall a, P a -> leaves (eP Q) (f a)) -> leaves (eP Q) (ebind t f).
  Proof.
    intros A B P Q t. induction t as [r|n k IH]; intros f LV K.
    - destruct r as [|a]; cbn in LV |- *; [exact I| exact (K a LV)].
    - cbn in LV |- *. intros rsp. exact (IH rsp f (LV rsp) K).
  Qed.

  Context (segs : list Segment) (at_node : node -> machine_state -> Prop).

  Lemma impl_ebind_contP : forall {A B C} (P : A -> Prop) (t : itree node (exc A)) (f : A -> itree node (exc B)) (g : A -> itree node (exc C)) Q1 Q ms,
    leaves (eP P) t ->
    impl segs at_node (ebind t f) Q1 ms ->
    (forall a ms', P a -> impl segs at_node (f a) Q1 ms' -> impl segs at_node (g a) Q ms') ->
    (forall ms', Q1 Unr ms' -> Q Unr ms') ->
    impl segs at_node (ebind t g) Q ms.
  Proof.
    intros A B C P t. induction t as [r|n k IH]; intros f g Q1 Q ms LV H K U.
    - destruct r as [|a]; cbn in LV, H |- *.
      + eapply evt_mono; [exact H| exact U].
      + exact (K a ms LV H).
    - cbn in LV, H |- *. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp. exact (IH rsp f g Q1 Q _ (LV rsp) (Hk rsp) K U).
  Qed.

  Lemma impl_ebind_assoc_r : forall {A B C} (t : itree node (exc A)) (f : A -> itree node (exc B)) (g : B -> itree node (exc C)) Q ms,
    impl segs at_node (ebind (ebind t f) g) Q ms -> impl segs at_node (ebind t (fun a => ebind (f a) g)) Q ms.
  Proof.
    intros A B C t. induction t as [r|n k IH]; intros f g Q ms H.
    - destruct r as [|a]; cbn in H |- *; exact H.
    - cbn in H |- *. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp. exact (IH rsp f g Q _ (Hk rsp)).
  Qed.

  Lemma impl_ebind_assoc_l : forall {A B C} (t : itree node (exc A)) (f : A -> itree node (exc B)) (g : B -> itree node (exc C)) Q ms,
    impl segs at_node (ebind t (fun a => ebind (f a) g)) Q ms -> impl segs at_node (ebind (ebind t f) g) Q ms.
  Proof.
    intros A B C t. induction t as [r|n k IH]; intros f g Q ms H.
    - destruct r as [|a]; cbn in H |- *; exact H.
    - cbn in H |- *. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp. exact (IH rsp f g Q _ (Hk rsp)).
  Qed.
End Leaves.

(** ** The same over MD (DslMonad), on any state type *)
Section MDLift.
  Context {St ptr TT HH : Type} (segs : list Segment).
  #[local] Abbreviation MDX := (MD St ptr TT HH).
  #[local] Abbreviation DSX := (dstate ptr TT HH).

  (** every Ok leaf of [m] at [d] (from any program state) satisfies [P] on its value and D-state *)
  Definition mleaves {A} (P : A -> DSX -> Prop) (m : MDX A) (d : DSX) : Prop :=
    forall s, leaves (eP (fun p : (A * DSX) * St => P (fst (fst p)) (snd (fst p)))) (m d s).

  Lemma mleaves_bindD : forall {A B} (P1 : A -> DSX -> Prop) (P : B -> DSX -> Prop) (m : MDX A) (f : A -> MDX B) d,
    mleaves P1 m d -> (forall a d', P1 a d' -> mleaves P (f a) d') -> mleaves P (bindD m f) d.
  Proof.
    intros A B P1 P m f d H1 H2 s. unfold bindD, mbind.
    eapply leaves_ebind; [exact (H1 s)|]. intros [[a d'] s'] HP. cbn in HP. exact (H2 a d' HP s').
  Qed.

  Lemma mleaves_retD : forall {A} (P : A -> DSX -> Prop) (a : A) d, P a d -> mleaves P (retD a) d.
  Proof. intros A P a d HP s. exact HP. Qed.

  Lemma mleaves_modifyD : forall (P : unit -> DSX -> Prop) f d, P tt (f d) -> mleaves P (modifyD f) d.
  Proof. intros P f d HP s. exact HP. Qed.

  Lemma mleaves_getD : forall (P : DSX -> DSX -> Prop) d, P d d -> mleaves P getD d.
  Proof. intros P d HP s. exact HP. Qed.

  Lemma mleaves_unrD : forall {A} (P : A -> DSX -> Prop) d, mleaves P unrD d.
  Proof. intros A P d s. exact I. Qed.

  Lemma mleaves_liftP : forall {A} (m : Monad.M St A) d, mleaves (fun _ d' => d' = d) (liftP m) d.
  Proof.
    intros A m d s. unfold liftP, mbind.
    eapply leaves_ebind; [apply (leaves_true (m s))| intros p _; reflexivity].
  Qed.

  Lemma mleaves_mono : forall {A} (P P' : A -> DSX -> Prop) (m : MDX A) d,
    mleaves P m d -> (forall a d', P a d' -> P' a d') -> mleaves P' m d.
  Proof.
    intros A P P' m d H K s. specialize (H s). revert H. generalize (m d s). intros t.
    induction t as [r|n k IH]; cbn; [destruct r as [|[[a d'] s']]; [auto| apply K]| intros Hk rsp; exact (IH rsp (Hk rsp))].
  Qed.

  Lemma implMD_bind_contP : forall {A B C} (P : A -> DSX -> Prop) (m : MDX A) (f : A -> MDX B) (g : A -> MDX C) d s Q1 Q ms,
    mleaves P m d ->
    implM segs (bindD m f d) s Q1 ms ->
    (forall a d' s' ms', P a d' -> implM segs (f a d') s' Q1 ms' -> implM segs (g a d') s' Q ms') ->
    implM segs (bindD m g d) s Q ms.
  Proof.
    intros A B C P m f g d s Q1 Q ms LV H K. unfold implM, bindD, mbind in *.
    eapply impl_ebind_contP; [exact (LV s)| exact H| |].
    - intros [[a d'] s'] ms' HP H'. cbn in HP, H' |- *. exact (K a d' s' ms' HP H').
    - intros ms' _. exact I.
  Qed.

  Lemma implMD_assoc_r : forall {A B C} (m : MDX A) (f : A -> MDX B) (g : B -> MDX C) d s Q ms,
    implM segs (bindD (bindD m f) g d) s Q ms -> implM segs (bindD m (fun a => bindD (f a) g) d) s Q ms.
  Proof.
    intros A B C m f g d s Q ms H. unfold implM, bindD, mbind in *.
    exact (impl_ebind_assoc_r segs _ (m d s) (fun p => f (fst (fst p)) (snd (fst p)) (snd p))
             (fun p => g (fst (fst p)) (snd (fst p)) (snd p)) _ _ H).
  Qed.

  Lemma implMD_assoc_l : forall {A B C} (m : MDX A) (f : A -> MDX B) (g : B -> MDX C) d s Q ms,
    implM segs (bindD m (fun a => bindD (f a) g) d) s Q ms -> implM segs (bindD (bindD m f) g d) s Q ms.
  Proof.
    intros A B C m f g d s Q ms H. unfold implM, bindD, mbind in *.
    exact (impl_ebind_assoc_l segs _ (m d s) (fun p => f (fst (fst p)) (snd (fst p)) (snd p))
             (fun p => g (fst (fst p)) (snd (fst p)) (snd p)) _ _ H).
  Qed.

  (** a lifted program action at two D-states: the leaves differ only in the D-state they carry *)
  Lemma implMD_liftP_d : forall {A B C} (m : Monad.M St A) (f : A -> MDX B) (g : A -> MDX C) d1 d2 s Q1 Q ms,
    implM segs (bindD (liftP m) f d1) s Q1 ms ->
    (forall a s' ms', implM segs (f a d1) s' Q1 ms' -> implM segs (g a d2) s' Q ms') ->
    implM segs (bindD (liftP m) g d2) s Q ms.
  Proof.
    intros A B C m f g d1 d2 s Q1 Q ms H K. unfold implM, bindD, liftP, mbind in *.
    apply (impl_ebind_assoc_r segs _ (m s) (fun p => Ret (Ok ((fst p, d1), snd p)))
             (fun p => f (fst (fst p)) (snd (fst p)) (snd p))) in H.
    apply (impl_ebind_assoc_l segs _ (m s) (fun p => Ret (Ok ((fst p, d2), snd p)))
             (fun p => g (fst (fst p)) (snd (fst p)) (snd p))).
    eapply impl_ebind_contP; [apply (leaves_true (m s))| exact H| |].
    - intros [a s'] ms' _ H'. cbn in H' |- *. exact (K a s' ms' H').
    - intros ms' _. exact I.
  Qed.
End MDLift.

(** ** The replay and the seam *)
Section Replay.
  Context {St ptr TT HH : Type} (segs : list Segment).
  #[local] Abbreviation MDX := (MD St ptr TT HH).
  #[local] Abbreviation DSX := (dstate ptr TT HH).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation RP := (replayD dmalloc dfree).

  (** the computation rules of getD / modifyD / retD under bindD, as implM steps (definitional) *)
  Lemma implMD_get_l : forall {B} (g : DSX -> MDX B) d s Q ms, implM segs (g d d) s Q ms -> implM segs (bindD getD g d) s Q ms.
  Proof. intros B g d s Q ms H0. exact H0. Qed.
  Lemma implMD_get_r : forall {B} (g : DSX -> MDX B) d s Q ms, implM segs (bindD getD g d) s Q ms -> implM segs (g d d) s Q ms.
  Proof. intros B g d s Q ms H0. exact H0. Qed.
  Lemma implMD_modify_l : forall {B} f (g : unit -> MDX B) d s Q ms,
    implM segs (g tt (f d)) s Q ms -> implM segs (bindD (modifyD f) g d) s Q ms.
  Proof. intros B f g d s Q ms H0. exact H0. Qed.
  Lemma implMD_modify_r : forall {B} f (g : unit -> MDX B) d s Q ms,
    implM segs (bindD (modifyD f) g d) s Q ms -> implM segs (g tt (f d)) s Q ms.
  Proof. intros B f g d s Q ms H0. exact H0. Qed.
  Lemma implMD_unr_bind : forall {A B} (g : A -> MDX B) d s Q ms, implM segs (bindD unrD g d) s Q ms.
  Proof. intros A B g d s Q ms. unfold implM, bindD, unrD, mbind, munr. cbn. apply evt_done. exact I. Qed.

  (** the D-state fields a replay never touches *)
  Definition dsame (d d' : DSX) : Prop :=
    d_sched32 d' = d_sched32 d /\ d_cfg d' = d_cfg d /\ d_alloc_n d' = d_alloc_n d.

  Lemma replayD_leaves : forall l d, mleaves (fun _ d' => dsame d d') (RP l) d.
  Proof.
    induction l as [|e l IH]; intros d.
    - cbn [replayD]. unfold ret. apply mleaves_retD. split; [reflexivity| split; reflexivity].
    - destruct e as [b req|tk|b]; cbn [replayD].
      + eapply mleaves_bindD; [apply mleaves_liftP|]. intros r d' ->.
        destruct r as [p|]; [| apply mleaves_unrD].
        unfold modify.
        eapply mleaves_bindD; [apply mleaves_modifyD with (P := fun _ d'' => d'' = sd_blocks d ((b, (p, req)) :: d_blocks d)); reflexivity|].
        intros _ d'' ->. eapply mleaves_mono; [apply IH|]. intros _ d3 (E1 & E2 & E3). split; [exact E1| split; [exact E2| exact E3]].
      + apply IH.
      + eapply mleaves_bindD; [apply mleaves_getD with (P := fun d1 d2 => d1 = d /\ d2 = d); split; reflexivity|].
        intros d1 d2 [-> ->]. destruct (blk_lookup b (d_blocks d)) as [[p n]|].
        * eapply mleaves_bindD; [apply mleaves_liftP|]. intros _ d' ->.
          unfold modify.
          eapply mleaves_bindD; [apply mleaves_modifyD with (P := fun _ d'' => d'' = sd_blocks d (blk_remove b (d_blocks d))); reflexivity|].
          intros _ d'' ->. eapply mleaves_mono; [apply IH|]. intros _ d3 (E1 & E2 & E3). split; [exact E1| split; [exact E2| exact E3]].
        * apply IH.
  Qed.

  (** a replay of [l1 ++ l2] = the replay of [l1], then of [l2] *)
  Lemma replayD_app : forall l1 l2 {B} (k : unit -> MDX B) d s Q ms,
    implM segs (bindD (RP l1) (fun _ => bindD (RP l2) k) d) s Q ms ->
    implM segs (bindD (RP (l1 ++ l2)) k d) s Q ms.
  Proof.
    induction l1 as [|e l1 IH]; intros l2 B k d s Q ms H0.
    - exact H0.
    - destruct e as [b req|tk|b]; cbn [replayD app] in H0 |- *.
      + apply implMD_assoc_l. apply implMD_assoc_r in H0.
        eapply implMD_bind_contP; [apply mleaves_liftP| exact H0|].
        intros r d' s' ms' -> H'. destruct r as [p|]; cbv beta iota in H' |- *; [| apply implMD_unr_bind].
        unfold modify in H' |- *.
        apply implMD_assoc_r in H'. apply implMD_modify_r in H'.
        apply implMD_assoc_l. apply implMD_modify_l. apply IH. exact H'.
      + apply IH. exact H0.
      + apply implMD_assoc_l. apply implMD_get_l. apply implMD_assoc_r in H0. apply implMD_get_r in H0.
        cbv beta in H0 |- *.
        destruct (blk_lookup b (d_blocks d)) as [[p n]|]; cbv beta iota in H0 |- *.
        * apply implMD_assoc_l. apply implMD_assoc_r in H0.
          eapply implMD_bind_contP; [apply mleaves_liftP| exact H0|].
          intros u d' s' ms' -> H'. unfold modify in H' |- *.
          apply implMD_assoc_r in H'. apply implMD_modify_r in H'.
          apply implMD_assoc_l. apply implMD_modify_l. apply IH. exact H'.
        * apply IH. exact H0.
  Qed.

  (** the counter a replay starts from does not matter once its tail sets it *)
  Lemma replayD_alloc_n : forall l {A} (a : A) (t1 t2 : Z) (d : DSX) s Q ms,
    implM segs (bindD (RP l) (fun _ => bindD (modifyD (fun d0 => sd_alloc_n d0 t2)) (fun _ => retD a)) (sd_alloc_n d t1)) s Q ms ->
    implM segs (bindD (RP l) (fun _ => bindD (modifyD (fun d0 => sd_alloc_n d0 t2)) (fun _ => retD a)) d) s Q ms.
  Proof.
    induction l as [|e l IH]; intros A a t1 t2 d s Q ms H0.
    - exact H0.
    - destruct e as [b req|tk|b]; cbn [replayD] in H0 |- *.
      + apply implMD_assoc_l. apply implMD_assoc_r in H0.
        eapply implMD_liftP_d; [exact H0|]. intros r s' ms' H'.
        destruct r as [p|]; cbv beta iota in H' |- *; [| apply implMD_unr_bind].
        unfold modify in H' |- *.
        apply implMD_assoc_r in H'. apply implMD_modify_r in H'.
        apply implMD_assoc_l. apply implMD_modify_l. apply (IH A a t1 t2). exact H'.
      + apply (IH A a t1 t2). exact H0.
      + apply implMD_assoc_l. apply implMD_get_l. apply implMD_assoc_r in H0. apply implMD_get_r in H0.
        cbv beta in H0 |- *.
        replace (d_blocks (sd_alloc_n d t1)) with (d_blocks d) in H0 by reflexivity.
        destruct (blk_lookup b (d_blocks d)) as [[p n]|]; cbv beta iota in H0 |- *.
        * apply implMD_assoc_l. apply implMD_assoc_r in H0.
          eapply implMD_liftP_d; [exact H0|]. intros u s' ms' H'. unfold modify in H' |- *.
          apply implMD_assoc_r in H'. apply implMD_modify_r in H'.
          apply implMD_assoc_l. apply implMD_modify_l. apply (IH A a t1 t2). exact H'.
        * apply (IH A a t1 t2). exact H0.
  Qed.

  (** a zliftD whose ghost run is known *)
  Lemma zliftD_unfold : forall {A} (req garb : Z -> Z -> Z) (m : ZIface.zhooks zghost -> ZIface.SM zghost A) (d : DSX) (a : A) (g : zghost) s Q ms,
    m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    (implM segs (zliftD dmalloc dfree req garb m d) s Q ms <->
     implM segs (bindD (RP (rev (zg_log g))) (fun _ => bindD (modifyD (fun d0 => sd_alloc_n d0 (zg_tick g))) (fun _ => retD a)) d) s Q ms).
  Proof.
    intros A req garb m d a g s Q ms E. unfold zliftD. split; intros H0.
    - apply implMD_get_r in H0. cbv beta in H0. rewrite E in H0. exact H0.
    - apply implMD_get_l. cbv beta. rewrite E. exact H0.
  Qed.

  (** ** ONE zliftD of [m] from its two parts: [m1]'s own zliftD, then [m2 a1]'s from the D-state it leaves. The runs:
      [m1] from the empty log gives (a1, g1); [m] gives the second part's events [l2] on top of g1's log; [m2 a1] from
      g1's tick with an empty log gives exactly [l2] *)
  Theorem zliftD_seq : forall {A B} req garb (m1 : ZIface.zhooks zghost -> ZIface.SM zghost A)
      (m2 : A -> ZIface.zhooks zghost -> ZIface.SM zghost B) (m : ZIface.zhooks zghost -> ZIface.SM zghost B)
      (d : DSX) a1 g1 a2 t2 l2 s Q1 Q ms,
    m1 (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a1, g1) ->
    m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a2, mkG t2 (d_sched32 d) (d_cfg d) (l2 ++ zg_log g1)) ->
    m2 a1 (hooksD req garb) (mkG (zg_tick g1) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a2, mkG t2 (d_sched32 d) (d_cfg d) l2) ->
    implM segs (zliftD dmalloc dfree req garb m1 d) s Q1 ms ->
    (forall d1 s1 ms1, Q1 (a1, d1) s1 ms1 -> implM segs (zliftD dmalloc dfree req garb (m2 a1) d1) s1 Q ms1) ->
    implM segs (zliftD dmalloc dfree req garb m d) s Q ms.
  Proof.
    intros A B req garb m1 m2 m d a1 g1 a2 t2 l2 s Q1 Q ms E1 E E2 H1 HC.
    apply (proj2 (zliftD_unfold req garb m d _ _ s Q ms E)). cbn [zg_log zg_tick].
    rewrite rev_app_distr. apply replayD_app.
    apply (proj1 (zliftD_unfold req garb m1 d _ _ s Q1 ms E1)) in H1.
    eapply implMD_bind_contP; [apply replayD_leaves| exact H1|].
    intros u D' s' ms' (S1 & S2 & S3) H'.
    apply implMD_modify_r in H'.
    assert (HE : evt segs (Q1 (a1, sd_alloc_n D' (zg_tick g1)) s') ms') by exact H'.
    eapply implM_evt; [exact HE|]. intros ms1 HQ.
    specialize (HC _ _ _ HQ).
    assert (E2' : m2 a1 (hooksD req garb) (mkG (d_alloc_n (sd_alloc_n D' (zg_tick g1))) (d_sched32 (sd_alloc_n D' (zg_tick g1)))
                                                (d_cfg (sd_alloc_n D' (zg_tick g1))) [])
                  = Prog.MRet (a2, mkG t2 (d_sched32 d) (d_cfg d) l2)).
    { cbn [d_alloc_n d_sched32 d_cfg sd_alloc_n]. rewrite S1, S2. exact E2. }
    apply (proj1 (zliftD_unfold req garb (m2 a1) _ _ _ s' Q ms1 E2')) in HC.
    cbn [zg_log zg_tick] in HC. apply (replayD_alloc_n _ a2 (zg_tick g1) t2 D'). exact HC.
  Qed.

  (** ** The block table's suffix rides along a replay whose frees hit only its prefix: compress2 / uncompress2 run their
      callee contracts at the empty table (no library list) and carry the result back to the caller's table *)
  Fixpoint nrem (b : N) (I : list N) : list N :=
    match I with [] => [] | b' :: I' => if (b' =? b)%N then I' else b' :: nrem b I' end.
  Fixpoint frees_ok (l : list zev) (I : list N) : Prop :=
    match l with
    | [] => True
    | ZA b _ :: l' => frees_ok l' (b :: I)
    | ZD _ :: l' => frees_ok l' I
    | ZF b :: l' => In b I /\ frees_ok l' (nrem b I)
    end.

  Lemma blk_lookup_app_in : forall b (T X : list (N * (ptr * Z))), In b (map fst T) ->
    blk_lookup b (T ++ X) = blk_lookup b T /\ exists pq, blk_lookup b T = Some pq.
  Proof.
    intros b T X. induction T as [|[b' pq] T IH]; cbn; intros H; [destruct H|].
    destruct (b' =? b)%N eqn:E; [split; [reflexivity| eexists; reflexivity]|].
    destruct H as [H|H]; [subst; rewrite N.eqb_refl in E; discriminate| exact (IH H)].
  Qed.

  Lemma blk_remove_app_in : forall b (T X : list (N * (ptr * Z))), In b (map fst T) ->
    blk_remove b (T ++ X) = blk_remove b T ++ X /\ map fst (blk_remove b T) = nrem b (map fst T).
  Proof.
    intros b T X. induction T as [|[b' pq] T IH]; cbn; intros H; [destruct H|].
    destruct (b' =? b)%N eqn:E; [split; reflexivity|].
    destruct H as [H|H]; [subst; rewrite N.eqb_refl in E; discriminate|].
    destruct (IH H) as [E1 E2]. rewrite E1. cbn. rewrite E2. split; reflexivity.
  Qed.

  Lemma d_blocks_sdb : forall (d : DSX) bs, d_blocks (sd_blocks d bs) = bs.
  Proof. intros d bs. destruct d; reflexivity. Qed.
  Lemma sd_blocks_twice : forall (d : DSX) bs bs', sd_blocks (sd_blocks d bs) bs' = sd_blocks d bs'.
  Proof. intros d bs bs'. destruct d; reflexivity. Qed.
  Lemma sd_blocks_self : forall (d : DSX), sd_blocks d (d_blocks d) = d.
  Proof. intros d. destruct d; reflexivity. Qed.

  Lemma replayD_tbl : forall l (T X : list (N * (ptr * Z))) {B} (k : unit -> MDX B) (d : DSX) s Q ms,
    frees_ok l (map fst T) ->
    implM segs (bindD (RP l) (fun u => bindD (modifyD (fun d' => sd_blocks d' (d_blocks d' ++ X))) (fun _ => k u)) (sd_blocks d T))
      s Q ms ->
    implM segs (bindD (RP l) k (sd_blocks d (T ++ X))) s Q ms.
  Proof.
    induction l as [|e l IH]; intros T X B k d s Q ms HF H0.
    - change (implM segs (bindD (modifyD (fun d' => sd_blocks d' (d_blocks d' ++ X))) (fun _ => k tt) (sd_blocks d T)) s Q ms) in H0.
      apply implMD_modify_r in H0.
      change (implM segs (k tt (sd_blocks (sd_blocks d T) (d_blocks (sd_blocks d T) ++ X))) s Q ms) in H0.
      rewrite d_blocks_sdb, sd_blocks_twice in H0. exact H0.
    - destruct e as [b req|tk|b]; cbn [replayD frees_ok] in HF, H0 |- *.
      + apply implMD_assoc_l. apply implMD_assoc_r in H0.
        eapply implMD_liftP_d; [exact H0|]. intros r s' ms' H'.
        destruct r as [p|]; cbv beta iota in H' |- *; [| apply implMD_unr_bind].
        unfold modify in H' |- *.
        apply implMD_assoc_r in H'. apply implMD_modify_r in H'.
        apply implMD_assoc_l. apply implMD_modify_l.
        rewrite d_blocks_sdb, sd_blocks_twice in H' |- *.
        change ((b, (p, req)) :: T ++ X) with (((b, (p, req)) :: T) ++ X).
        apply (IH ((b, (p, req)) :: T) X B k d); [exact HF| exact H'].
      + apply IH; [exact HF| exact H0].
      + destruct HF as [HI HF].
        apply implMD_assoc_l. apply implMD_get_l. apply implMD_assoc_r in H0. apply implMD_get_r in H0.
        cbv beta in H0 |- *. rewrite d_blocks_sdb in H0 |- *.
        destruct (blk_lookup_app_in b T X HI) as [EL [[p n] ES]]. rewrite EL. rewrite ES in H0 |- *.
        cbv beta iota in H0 |- *.
        apply implMD_assoc_l. apply implMD_assoc_r in H0.
        eapply implMD_liftP_d; [exact H0|]. intros u s' ms' H'. unfold modify in H' |- *.
        apply implMD_assoc_r in H'. apply implMD_modify_r in H'.
        apply implMD_assoc_l. apply implMD_modify_l.
        rewrite !d_blocks_sdb, !sd_blocks_twice in H' |- *.
        destruct (blk_remove_app_in b T X HI) as [ER EM]. rewrite ER.
        apply IH; [rewrite EM; exact HF| exact H'].
  Qed.

  (** a zliftD at the empty table, carried back to the table [d_blocks d] *)
  Theorem zliftD_tbl : forall {A} (req garb : Z -> Z -> Z) (m : ZIface.zhooks zghost -> ZIface.SM zghost A) (d : DSX) a g s Q ms,
    m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    frees_ok (rev (zg_log g)) [] ->
    implM segs (zliftD dmalloc dfree req garb m (sd_blocks d [])) s
      (fun r s' ms' => Q (fst r, sd_blocks (snd r) (d_blocks (snd r) ++ d_blocks d)) s' ms') ms ->
    implM segs (zliftD dmalloc dfree req garb m d) s Q ms.
  Proof.
    intros A req garb m d a g s Q ms E HF H.
    assert (E0 : m (hooksD req garb) (mkG (d_alloc_n (sd_blocks d [])) (d_sched32 (sd_blocks d [])) (d_cfg (sd_blocks d [])) [])
                 = Prog.MRet (a, g)) by (destruct d; exact E).
    apply (proj1 (zliftD_unfold req garb m (sd_blocks d []) a g s _ ms E0)) in H.
    apply (proj2 (zliftD_unfold req garb m d a g s Q ms E)).
    rewrite <- (sd_blocks_self d) at 1.
    apply (replayD_tbl (rev (zg_log g)) [] (d_blocks d) (fun _ => bindD (modifyD (fun d0 => sd_alloc_n d0 (zg_tick g))) (fun _ => retD a))
             d s Q ms HF).
    eapply implMD_bind_contP; [apply replayD_leaves| exact H|].
    intros u D' s' ms' _ H'.
    apply implMD_modify_l. apply implMD_modify_l. apply implMD_modify_r in H'.
    replace (sd_alloc_n (sd_blocks D' (d_blocks D' ++ d_blocks d)) (zg_tick g))
      with (sd_blocks (sd_alloc_n D' (zg_tick g)) (d_blocks (sd_alloc_n D' (zg_tick g)) ++ d_blocks d)) by (destruct D'; reflexivity).
    exact H'.
  Qed.
End Replay.
