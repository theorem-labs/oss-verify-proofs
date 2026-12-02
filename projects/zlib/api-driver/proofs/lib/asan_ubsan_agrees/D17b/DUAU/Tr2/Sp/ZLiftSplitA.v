(* pc-inflate (          step (5), r0           ): SPLITTING a zliftD run at its first hook call, in the footprint form
   (D6A/ImplA.implMDA), with no functional extensionality (ZKillPendA's semantic style: binds through
   ImplAKit.implMDA_bind and ZKillPendA.implMDA_bind_inv). A whole-call statement over
   [zliftD dmalloc dfree req garb (fun hk => inflateInit2_m hk ..)] (A_i2wStmt, A_d2wStmt, A_copyCS's copy calls) is
   proved by machine pieces between the hook calls, and the hooks' own statements (A_hookStmt.zalloc_hookA /
   zfree_hookA) are over [zliftD .. (fun hk => zalloc hk ..)]: [zliftD_splitA] turns the first into a bind of the
   second, for a continuation that does not read the log (log-transparent, as every program built from the logging
   hooks is). The tools, for any allocator:
   - [trans_revA]: a computation run at [T d] is the run at [d] with [T] on the result's table (replayD for a [T] that
     keeps the blocks: sd_alloc_n);
   - [keeps_invA]: a reflexive transitive relation between the entry table and every result's (replayD keeps the
     schedule, the configuration and the counter);
   - [replayD_appA]: the replay of a concatenation is the two replays in sequence;
   - [implMDA_bindD_assocA] / [implMDA_bindD_assoc_revA] / [implMDA_bindD_congA]: the D-monad's bind laws, semantically. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZKillPendA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad ZHooksD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.

(* ===================================================================== *)
(** ** The D-monad's bind laws, semantically                              *)
(* ===================================================================== *)
Section BindLaws.
  Context {rc : runConstT}.

  Lemma implMDA_bindD_assocA : forall {A B C} RNG (m : MDA A) (f : A -> MDA B) (g : B -> MDA C) (d : DS) s Q ms,
    implMDA RNG (bindD (bindD m f) g d) s Q ms -> implMDA RNG (bindD m (fun a => bindD (f a) g) d) s Q ms.
  Proof.
    intros A B C RNG m f g d s Q ms H. unfold bindD in *.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZKillPendA.implMDA_bind_inv in H.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZKillPendA.implMDA_bind_inv in H.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros p s' RNG' ms' H'. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind; [exact H'|].
    intros r s'' RNG'' ms'' H''. exact H''.
  Qed.

  Lemma implMDA_bindD_assoc_revA : forall {A B C} RNG (m : MDA A) (f : A -> MDA B) (g : B -> MDA C) (d : DS) s Q ms,
    implMDA RNG (bindD m (fun a => bindD (f a) g) d) s Q ms -> implMDA RNG (bindD (bindD m f) g d) s Q ms.
  Proof.
    intros A B C RNG m f g d s Q ms H. unfold bindD in *.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZKillPendA.implMDA_bind_inv in H.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind; [exact H|].
      intros p s' RNG' ms' H'. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZKillPendA.implMDA_bind_inv in H'. exact H'.
    - intros r s'' RNG'' ms'' H''. exact H''.
  Qed.

  (** a bind whose first computation is replaced by one that implies it, and whose continuation likewise *)
  Lemma implMDA_bindD_congA : forall {A B} RNG (m m' : MDA A) (f f' : A -> MDA B) (d : DS) s Q ms,
    (forall (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) s1 RNG1 ms1,
       implMDA RNG1 (m' d) s1 Q1 ms1 -> implMDA RNG1 (m d) s1 Q1 ms1) ->
    (forall a d1 s1 RNG1 ms1, implMDA RNG1 (f' a d1) s1 Q ms1 -> implMDA RNG1 (f a d1) s1 Q ms1) ->
    implMDA RNG (bindD m' f' d) s Q ms -> implMDA RNG (bindD m f d) s Q ms.
  Proof.
    intros A B RNG m m' f f' d s Q ms Hm Hf H. unfold bindD in *.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZKillPendA.implMDA_bind_inv in H. apply Hm in H.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d1] s1 RNG1 ms1 H1. cbn [fst snd] in H1 |- *. apply Hf. exact H1.
  Qed.

  Lemma bindD_getD_A : forall {A} (f : DS -> MDA A) (d : DS), bindD getD f d = f d d.
  Proof. intros A f d. reflexivity. Qed.

  (** the bind rule and its converse at the D-monad *)
  Lemma implMDA_bindD_fwdA : forall {A B} RNG (m : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (m d) s Q1 ms ->
    (forall a d1 s1 RNG1 ms1, Q1 (a, d1) s1 RNG1 ms1 -> implMDA RNG1 (f a d1) s1 Q ms1) ->
    implMDA RNG (bindD m f d) s Q ms.
  Proof.
    intros A B RNG m f d s Q1 Q ms H K. unfold bindD.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d1] s1 RNG1 ms1 H1. exact (K a d1 s1 RNG1 ms1 H1).
  Qed.
  Lemma implMDA_bindD_invA : forall {A B} RNG (m : MDA A) (f : A -> MDA B) (d : DS) s Q ms,
    implMDA RNG (bindD m f d) s Q ms ->
    implMDA RNG (m d) s (fun r s1 RNG1 ms1 => implMDA RNG1 (f (fst r) (snd r)) s1 Q ms1) ms.
  Proof. intros A B RNG m f d s Q ms H. unfold bindD in H. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZKillPendA.implMDA_bind_inv _ _ _ _ _ _ H). Qed.
End BindLaws.

(* ===================================================================== *)
(** ** A computation at a transformed table                               *)
(* ===================================================================== *)
Section TransA.
  Context {rc : runConstT}.
  Variable T : DS -> DS.
  Definition liftTA {A} (r : A * DS) : A * DS := (fst r, T (snd r)).
  (** the run at [T d] is the run at [d] with [T] on the result's table *)
  Definition trans_revA {A} (m : MDA A) : Prop :=
    forall RNG (d : DS) (s : PStateA) (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop) ms,
      implMDA RNG (m (T d)) s Q ms -> implMDA RNG (m d) s (fun r s' RNG' ms' => Q (liftTA r) s' RNG' ms') ms.

  Lemma trev_retA : forall {A} (a : A), trans_revA (retD a).
  Proof. intros A a RNG d s Q ms H. exact H. Qed.
  Lemma trev_unrA : forall {A}, trans_revA (A:=A) unrD.
  Proof. intros A RNG d s Q ms _. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_unr. Qed.
  Lemma trev_liftPA : forall {A} (m0 : Monad.M PStateA A), trans_revA (liftP m0).
  Proof.
    intros A m0 RNG d s Q ms H. unfold liftP in *. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZKillPendA.implMDA_bind_inv in H.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind; [exact H|]. intros a s' RNG' ms' H'. exact H'.
  Qed.
  Lemma trev_modifyA : forall (R : DS -> DS), (forall d, R (T d) = T (R d)) -> trans_revA (modifyD R).
  Proof. intros R HR RNG d s Q ms H. unfold modifyD in *. rewrite HR in H. exact H. Qed.
  Lemma trev_bindA : forall {A B} (m : MDA A) (g : A -> MDA B), trans_revA m -> (forall a, trans_revA (g a)) ->
    trans_revA (bindD m g).
  Proof.
    intros A B m g Hm Hg RNG d s Q ms H. unfold bindD in *.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZKillPendA.implMDA_bind_inv in H. apply Hm in H.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind RNG (m d) (fun p => g (fst p) (snd p)) s
              (fun p s' RNG' ms' => implMDA RNG' (g (fst p) (snd p)) s' (fun r s'' RNG'' ms'' => Q (liftTA r) s'' RNG'' ms'') ms')).
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono; [exact H|].
      intros [a d1] s1 RNG1 ms1 H1. cbn [fst snd liftTA] in H1 |- *. apply (Hg a). exact H1.
    - intros p s' RNG' ms' H'. exact H'.
  Qed.
End TransA.

(* ===================================================================== *)
(** ** An invariant between the entry table and every result's            *)
(* ===================================================================== *)
Section InvA.
  Context {rc : runConstT}.
  Variable P : DS -> DS -> Prop.
  Hypothesis P_refl : forall d, P d d.
  Hypothesis P_trans : forall d1 d2 d3, P d1 d2 -> P d2 d3 -> P d1 d3.
  Definition keeps_invA {A} (m : MDA A) : Prop :=
    forall RNG (d : DS) (s : PStateA) (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop) ms,
      implMDA RNG (m d) s Q ms -> implMDA RNG (m d) s (fun r s' RNG' ms' => P d (snd r) /\ Q r s' RNG' ms') ms.

  Lemma kinv_retA : forall {A} (a : A), keeps_invA (retD a).
  Proof.
    intros A a RNG d s Q ms H. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
    eapply evtF_mono; [exact H|]. intros ms' H'. split; [apply P_refl| exact H'].
  Qed.
  Lemma kinv_unrA : forall {A}, keeps_invA (A:=A) unrD.
  Proof. intros A RNG d s Q ms _. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_unr. Qed.
  Lemma kinv_liftPA : forall {A} (m0 : Monad.M PStateA A), keeps_invA (liftP m0).
  Proof.
    intros A m0 RNG d s Q ms H. unfold liftP in *. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZKillPendA.implMDA_bind_inv in H.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind; [exact H|]. intros a s' RNG' ms' H'.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret. eapply evtF_mono; [exact H'|].
    intros ms'' H''. split; [apply P_refl| exact H''].
  Qed.
  Lemma kinv_modifyA : forall (R : DS -> DS), (forall d, P d (R d)) -> keeps_invA (modifyD R).
  Proof.
    intros R HR RNG d s Q ms H. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
    eapply evtF_mono; [exact H|]. intros ms' H'. split; [apply HR| exact H'].
  Qed.
  Lemma kinv_bindA : forall {A B} (m : MDA A) (g : A -> MDA B), keeps_invA m -> (forall a, keeps_invA (g a)) ->
    keeps_invA (bindD m g).
  Proof.
    intros A B m g Hm Hg RNG d s Q ms H. unfold bindD in *.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZKillPendA.implMDA_bind_inv in H. apply Hm in H.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros [a d1] s1 RNG1 ms1 [P1 H1]. cbn [fst snd] in H1 |- *. apply (Hg a) in H1.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono; [exact H1|].
    intros r s2 RNG2 ms2 [P2 H2]. split; [exact (P_trans _ _ _ P1 P2)| exact H2].
  Qed.
End InvA.

(* ===================================================================== *)
(** ** The replay                                                         *)
(* ===================================================================== *)
Section Replay.
  Context {rc : runConstT}.
  Variable dmalloc : Z -> Monad.M PStateA (option aptrA).
  Variable dfree : aptrA -> Monad.M PStateA unit.
  #[local] Abbreviation RP := (replayD dmalloc dfree (T:=zt) (H:=zobj)).

  (** a table transform that keeps the blocks and commutes with setting them *)
  Lemma replayD_trevA : forall (T : DS -> DS), (forall d, d_blocks (T d) = d_blocks d) ->
    (forall d bs, sd_blocks (T d) bs = T (sd_blocks d bs)) -> forall l, trans_revA T (RP l).
  Proof.
    intros T HB HS. induction l as [|e l IH].
    - exact (trev_retA T tt).
    - destruct e as [b r| tk| b]; [| exact IH|].
      + apply trev_bindA; [apply trev_liftPA|]. intros [p|]; [| apply trev_unrA].
        apply trev_bindA; [| intros _; exact IH]. apply trev_modifyA. intros d. rewrite HB, HS. reflexivity.
      + intros RNG d s Q ms H. cbn [replayD] in H |- *. rewrite bindD_getD_A in H |- *. rewrite HB in H. revert H.
        destruct (blk_lookup b (d_blocks d)) as [[p q]|]; intros H; [| exact (IH RNG d s Q ms H)].
        refine (trev_bindA T _ _ (trev_liftPA T _) (fun _ => trev_bindA T _ _ (trev_modifyA T _ _) (fun _ => IH)) RNG d s Q ms H).
        intros d0. rewrite HB, HS. reflexivity.
  Qed.

  (** the fields the replay never writes: the schedule, the configuration, the counter *)
  Definition rkeepA (d d' : DS) : Prop := d_sched32 d' = d_sched32 d /\ d_cfg d' = d_cfg d /\ d_alloc_n d' = d_alloc_n d.
  Lemma rkeepA_refl : forall d, rkeepA d d.  Proof. intros d. repeat split. Qed.
  Lemma rkeepA_trans : forall d1 d2 d3, rkeepA d1 d2 -> rkeepA d2 d3 -> rkeepA d1 d3.
  Proof. intros d1 d2 d3 (A1 & B1 & C1) (A2 & B2 & C2). unfold rkeepA. rewrite A2, B2, C2. auto. Qed.
  Lemma replayD_keepsA : forall l, keeps_invA rkeepA (RP l).
  Proof.
    induction l as [|e l IH].
    - exact (kinv_retA rkeepA rkeepA_refl tt).
    - destruct e as [b r| tk| b]; [| exact IH|].
      + apply (kinv_bindA rkeepA rkeepA_trans); [apply (kinv_liftPA rkeepA rkeepA_refl)|]. intros [p|]; [| apply kinv_unrA].
        apply (kinv_bindA rkeepA rkeepA_trans); [| intros _; exact IH]. apply kinv_modifyA. intros d. destruct d; repeat split.
      + intros RNG d s Q ms H. cbn [replayD] in H |- *. rewrite bindD_getD_A in H |- *. revert H.
        destruct (blk_lookup b (d_blocks d)) as [[p q]|]; intros H; [| exact (IH RNG d s Q ms H)].
        refine (kinv_bindA rkeepA rkeepA_trans _ _ (kinv_liftPA rkeepA rkeepA_refl _)
                  (fun _ => kinv_bindA rkeepA rkeepA_trans _ _ (kinv_modifyA rkeepA _ _) (fun _ => IH)) RNG d s Q ms H).
        intros d0. destruct d0; repeat split.
  Qed.

  (** the replay of a concatenation *)
  Lemma replayD_appA : forall l1 l2 RNG (d : DS) s Q ms,
    implMDA RNG (bindD (RP l1) (fun _ => RP l2) d) s Q ms -> implMDA RNG (RP (l1 ++ l2) d) s Q ms.
  Proof.
    induction l1 as [|e l1 IH]; intros l2 RNG d s Q ms H.
    - exact H.
    - destruct e as [b r| tk| b]; cbn [app replayD] in H |- *.
      + apply implMDA_bindD_assocA in H.
        refine (implMDA_bindD_congA _ _ _ _ _ _ _ _ _ _ _ H); [intros; assumption|].
        intros [p|] d1 s1 RNG1 ms1 H1; cbv beta iota in H1 |- *;
          [| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_unr].
        apply implMDA_bindD_assocA in H1.
        refine (implMDA_bindD_congA _ _ _ _ _ _ _ _ _ _ _ H1); [intros; assumption|].
        intros [] d2 s2 RNG2 ms2 H2. exact (IH l2 RNG2 d2 s2 Q ms2 H2).
      + exact (IH l2 RNG d s Q ms H).
      + apply implMDA_bindD_assocA in H. rewrite bindD_getD_A in H |- *. cbv beta in H |- *. revert H.
        destruct (blk_lookup b (d_blocks d)) as [[p q]|]; intros H.
        * apply implMDA_bindD_assocA in H.
          refine (implMDA_bindD_congA _ _ _ _ _ _ _ _ _ _ _ H); [intros; assumption|].
          intros [] d1 s1 RNG1 ms1 H1.
          apply implMDA_bindD_assocA in H1.
          refine (implMDA_bindD_congA _ _ _ _ _ _ _ _ _ _ _ H1); [intros; assumption|].
          intros [] d2 s2 RNG2 ms2 H2. exact (IH l2 RNG2 d2 s2 Q ms2 H2).
        * exact (IH l2 RNG d s Q ms H).
  Qed.
End Replay.

(* ===================================================================== *)
(** ** THE SPLIT                                                          *)
(* ===================================================================== *)
Section Split.
  Context {rc : runConstT}.
  Variable dmalloc : Z -> Monad.M PStateA (option aptrA).
  Variable dfree : aptrA -> Monad.M PStateA unit.
  #[local] Abbreviation RP := (replayD dmalloc dfree (T:=zt) (H:=zobj)).
  #[local] Abbreviation ZL := (ZHooksD.zliftD dmalloc dfree (T:=zt) (H:=zobj)).

  (** zliftD of a run that returns: its replay, the counter, the result *)
  Lemma zliftD_runA : forall {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (d : DS) a g RNG s Q ms,
    m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    implMDA RNG (ZL req garb m d) s Q ms <->
    implMDA RNG (bindD (RP (rev (zg_log g))) (fun _ => bindD (modifyD (fun d0 => sd_alloc_n d0 (zg_tick g))) (fun _ => retD a)) d)
      s Q ms.
  Proof. intros A req garb m d a g RNG s Q ms E. unfold ZHooksD.zliftD. rewrite bindD_getD_A. cbv beta. rewrite E. reflexivity. Qed.
  (** ... and of a run that does not: unreachable *)
  Lemma zliftD_nrunA : forall {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (d : DS) RNG s Q ms,
    (forall a g, m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) <> Prog.MRet (a, g)) ->
    implMDA RNG (ZL req garb m d) s Q ms.
  Proof.
    intros A req garb m d RNG s Q ms N. unfold ZHooksD.zliftD. rewrite bindD_getD_A. cbv beta.
    destruct (m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])) as [[a g]| bs k| c| k] eqn:E;
      [exfalso; exact (N a g eq_refl)| | |]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_unr.
  Qed.

  (** zliftD of [m1 >>= k] is zliftD of [m1], then zliftD of [k b] at the table it leaves: [m1] keeps the schedule and
      the configuration, and [k b] does not read the log *)
  Theorem zliftD_splitA : forall {A B} (req garb : Z -> Z -> Z) (m1 : zhooks zghost -> SM zghost B)
      (k : B -> zhooks zghost -> SM zghost A),
    (forall t sc cf b g, m1 (hooksD req garb) (mkG t sc cf []) = Prog.MRet (b, g) -> zg_sched32 g = sc /\ zg_cfg g = cf) ->
    (forall b t sc cf l a g, k b (hooksD req garb) (mkG t sc cf []) = Prog.MRet (a, g) ->
       k b (hooksD req garb) (mkG t sc cf l) = Prog.MRet (a, mkG (zg_tick g) (zg_sched32 g) (zg_cfg g) (zg_log g ++ l))) ->
    (forall b t sc cf l, (forall a g, k b (hooksD req garb) (mkG t sc cf []) <> Prog.MRet (a, g)) ->
       forall a g, k b (hooksD req garb) (mkG t sc cf l) <> Prog.MRet (a, g)) ->
    forall RNG (d : DS) s Q ms,
      implMDA RNG (bindD (ZL req garb m1) (fun b => ZL req garb (k b)) d) s Q ms ->
      implMDA RNG (ZL req garb (fun hk => sbind (m1 hk) (fun b => k b hk)) d) s Q ms.
  Proof.
    intros A B req garb m1 k HM1 HK HKn RNG d s Q ms H.
    destruct (m1 (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])) as [[b g1]| bs k1| c| k1] eqn:E1.
    2-4: (apply zliftD_nrunA; intros a g; cbv beta; unfold sbind; rewrite E1; discriminate).
    destruct (HM1 _ _ _ _ _ E1) as [ES EC].
    destruct g1 as [t1 sc1 cf1 l1]. cbn [zg_sched32 zg_cfg zg_tick zg_log] in ES, EC. subst sc1 cf1.
    destruct (k b (hooksD req garb) (mkG t1 (d_sched32 d) (d_cfg d) [])) as [[a g2]| bs k2| c| k2] eqn:E2.
    2-4: (apply zliftD_nrunA; intros a g; cbv beta; unfold sbind; rewrite E1; cbn [Prog.mbind fst snd];
          refine (HKn b t1 (d_sched32 d) (d_cfg d) l1 _ a g); intros a0 g0 E0; rewrite E2 in E0; discriminate E0).
    (* the composite run returns: the goal in its replay form *)
    assert (EC2 : (fun hk => sbind (m1 hk) (fun b => k b hk)) (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
                  = Prog.MRet (a, mkG (zg_tick g2) (zg_sched32 g2) (zg_cfg g2) (zg_log g2 ++ l1))).
    { cbv beta. unfold sbind. rewrite E1. cbn [Prog.mbind fst snd]. exact (HK b t1 (d_sched32 d) (d_cfg d) l1 a g2 E2). }
    apply (proj2 (zliftD_runA req garb _ d a _ RNG s Q ms EC2)). cbn [zg_log zg_tick]. rewrite rev_app_distr.
    (* H with the first run in its replay form *)
    assert (H1 : implMDA RNG (bindD (bindD (RP (rev l1)) (fun _ => bindD (modifyD (fun d0 => sd_alloc_n d0 t1)) (fun _ => retD b)))
                                    (fun b0 => ZL req garb (k b0)) d) s Q ms).
    { refine (implMDA_bindD_congA _ _ _ _ _ _ _ _ _ _ _ H).
      - intros Q1 s1 RNG1 ms1 HQ. exact (proj1 (zliftD_runA req garb m1 d b _ RNG1 s1 Q1 ms1 E1) HQ).
      - intros; assumption. }
    clear H. apply implMDA_bindD_assocA in H1. apply implMDA_bindD_invA in H1.
    apply (replayD_keepsA dmalloc dfree) in H1.
    (* the goal: the two replays in sequence, then the counter and the result *)
    refine (implMDA_bindD_congA _ _ (bindD (RP (rev l1)) (fun _ => RP (rev (zg_log g2)))) _ _ _ _ _ _ _ _ _).
    { intros Q1 s1 RNG1 ms1 HQ. exact (replayD_appA dmalloc dfree (rev l1) (rev (zg_log g2)) RNG1 d s1 Q1 ms1 HQ). }
    { intros a0 d0 s0 RNG0 ms0 HX. exact HX. }
    apply implMDA_bindD_assoc_revA.
    eapply implMDA_bindD_fwdA; [exact H1|]. cbv beta.
    intros [] d1 s1 RNG1 ms1 ((ES1 & EC1 & EN1) & H4). cbn [snd fst] in ES1, EC1, EN1, H4.
    (* the first run's tail is the second run at sd_alloc_n d1 t1 *)
    change (implMDA RNG1 (ZL req garb (k b) (sd_alloc_n d1 t1)) s1 Q ms1) in H4.
    assert (Ek : k b (hooksD req garb) (mkG t1 (d_sched32 d1) (d_cfg d1) []) = Prog.MRet (a, g2)) by (rewrite ES1, EC1; exact E2).
    apply (proj1 (zliftD_runA req garb (k b) (sd_alloc_n d1 t1) a g2 RNG1 s1 Q ms1 Ek)) in H4.
    (* its replay moved back from sd_alloc_n d1 t1 to d1: the last counter store erases t1 *)
    apply implMDA_bindD_invA in H4.
    apply (replayD_trevA dmalloc dfree (fun d0 => sd_alloc_n d0 t1)) in H4.
    2: { intros d0. destruct d0; reflexivity. }
    2: { intros d0 bs. destruct d0; reflexivity. }
    eapply implMDA_bindD_fwdA; [exact H4|]. cbv beta.
    intros [] d2 s2 RNG2 ms2 H5. cbn [fst snd liftTA] in H5. exact H5.
  Qed.
End Split.
