(* pc-inflate (          step (4), r0           ):        's DslSpec/ZKillPend (U's A_hputL: a destructor whose frees
   avoid the pending stream's grants runs the same with the grants in front of the block table) over the ASan model:
   - the footprint form: [pend_okA] is the transport of D6A/ImplA.implMDA from the table [d] to [addnbA d], the result's
     table carrying the grants (ZKillPend.pend_ok + implM_addnb in one), so no functional extensionality is needed: the
     binds go through ImplAKit.implMDA_bind and its converse [implMDA_bind_inv];
   - any allocator: ZArmsD's destructors over any dmalloc / dfree (amallocD RESV / afreeD at the ASan instance).
   A_hputLA (the proof of A_hputLS.hput_siteLA_stmt) runs the slot victim's destructor at the table without the grants
   and lifts it here. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad ZHooksD ZLogFacts ArmSpecA ZArmsD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.

(** the destructors' frees in id order (LibInvD.rev_dend_frees / rev_iend_frees over LibRepA's id lists) *)
Lemma rev_dend_freesA ds : rev (dend_frees ds) = map ZF (rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.def_blksA ds)).
Proof.
  unfold dend_frees, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.def_blksA. cbn [rev]. rewrite !rev_app_distr, !map_app. cbn.
  destruct (ds_pending_buf_blk ds), (ds_head_blk ds), (ds_prev_blk ds), (ds_window_blk ds); reflexivity.
Qed.
Lemma rev_iend_freesA st : rev (iend_frees st) = map ZF (rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.inf_blksA st)).
Proof. unfold iend_frees, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.inf_blksA. cbn [rev]. destruct (is_window_blk st); reflexivity. Qed.

Section BindInv.
  Context {rc : runConstT}.
  (** the converse of the bind rule, under the footprint semantics *)
  Lemma implS_bind_inv : forall {A B} RNG (t : itree node A) (k : A -> itree node B)
      (Q : B -> footprint -> machine_state -> Prop) ms,
    implS psegs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.ITree.bind node t k) Q ms ->
    implS psegs RNG t (fun a RNG' ms' => implS psegs RNG' (k a) Q ms') ms.
  Proof.
    intros A B RNG t; revert RNG. induction t as [r|n k0 IH]; intros RNG k Q ms H.
    - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.ITree.bind] in H. apply implF_ret_intro. apply evtF_done. exact H.
    - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. apply IH. exact (Hk rsp RNG' HF).
  Qed.

  Lemma implMDA_bind_inv : forall {A B} RNG (ma : Monad.M PStateA A) (f : A -> Monad.M PStateA B) (s : PStateA)
      (Q : B -> PStateA -> footprint -> machine_state -> Prop) ms,
    implMDA RNG (mbind ma f) s Q ms ->
    implMDA RNG ma s (fun a s' RNG' ms' => implMDA RNG' (f a) s' Q ms') ms.
  Proof.
    intros A B RNG ma f s Q ms H. unfold implMDA, mbind, ebind in *.
    eapply implF_mono; [exact (implS_bind_inv RNG (ma s) _ _ ms H)|].
    intros [|[a s']] RNG' ms' H'; cbn in H' |- *; [exact I| exact H'].
  Qed.
End BindInv.

(* ===================================================================== *)
(** ** The pending prefix *)
(* ===================================================================== *)
Section PendA.
  Context {rc : runConstT}.
  Variable nb : list (N * (aptrA * Z)).
  Definition addnbA (d : DS) : DS := sd_blocks d (nb ++ d_blocks d).
  Definition liftnbA {A} (r : A * DS) : A * DS := (fst r, addnbA (snd r)).
  (** "runs the same with the grants carried along", in the footprint form *)
  Definition pend_okA {A} (m : MDA A) : Prop :=
    forall RNG (d : DS) (s : PStateA) (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop) ms,
      implMDA RNG (m d) s (fun r s' RNG' ms' => Q (liftnbA r) s' RNG' ms') ms -> implMDA RNG (m (addnbA d)) s Q ms.

  Lemma hclr_addnbA : forall i d, hclr i (addnbA d) = addnbA (hclr i d).
  Proof. intros i d. destruct d; reflexivity. Qed.
  Lemma d_blocks_addnbA d : d_blocks (addnbA d) = nb ++ d_blocks d.  Proof. destruct d; reflexivity. Qed.
  Lemma d_h_addnbA d : d_h (addnbA d) = d_h d.  Proof. destruct d; reflexivity. Qed.
  Lemma kill_frame_addnbA : forall (dc dk : DS), kill_frame dc dk -> kill_frame (addnbA dc) (addnbA dk).
  Proof.
    intros dc dk [E S]. constructor.
    - rewrite d_blocks_addnbA. unfold addnbA. rewrite E at 1. reflexivity.
    - rewrite !d_blocks_addnbA. intros x Hx. apply in_app_or in Hx as [Hx|Hx]; apply in_or_app; [left; exact Hx| right; exact (S x Hx)].
  Qed.
  (** the grants-free view [sd_blocks d bl] of a D-state and the grants put back in front (U's A_hputL) *)
  Lemma addnb_sdbA : forall (d : DS) bl, d_blocks d = nb ++ bl -> addnbA (sd_blocks d bl) = d.
  Proof. intros d bl E. unfold addnbA. destruct d; cbn in *. rewrite E. reflexivity. Qed.
  Lemma pend_shapeA : forall (d : DS) bl X, d_blocks d = nb ++ bl ->
    sd_blocks (sd_h (sd_blocks d bl) X) (nb ++ d_blocks (sd_blocks d bl)) = sd_h d X.
  Proof. intros d bl X E. destruct d; cbn in *. rewrite E. reflexivity. Qed.
  Lemma dinv_blocksA : forall (d : DS) bl, dinv d -> ids_ok bl (d_alloc_n d) -> dinv (sd_blocks d bl).
  Proof. intros d bl [W L A H0 B I] IO. constructor; cbn; try assumption. destruct W; constructor; cbn; assumption. Qed.
  (** the grants in front of a smaller table keep the block-id invariant *)
  Lemma ids_ok_addnbA : forall (X Y : list (N * (aptrA * Z))) n, ids_ok (nb ++ Y) n -> ids_ok X n ->
    (forall b x, In b (map fst nb) -> In x X -> fst x <> b) -> ids_ok (nb ++ X) n.
  Proof.
    intros X Y n [F1 N1] [F2 N2] FR. split.
    - apply Forall_app. split; [| exact F2]. apply Forall_app in F1. exact (proj1 F1).
    - rewrite map_app in N1 |- *. apply NoDup_app_remove_r in N1.
      assert (FR' : forall b, In b (map fst nb) -> In b (map fst X) -> False).
      { intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FR b x Hb Hx Ex). }
      clear FR. revert N1 N2 FR'. generalize (map fst X) as l2. generalize (map fst nb) as l1.
      intros l1 l2 Na Nb FR'. induction l1 as [| a l IH]; [exact Nb|]. inversion Na as [| ? ? Hn Na']; subst. cbn [app].
      constructor.
      + intros Hin. apply in_app_or in Hin as [Hin | Hin]; [exact (Hn Hin)|]. exact (FR' a (or_introl eq_refl) Hin).
      + apply IH; [exact Na'|]. intros b Hb Hb'. exact (FR' b (or_intror Hb) Hb').
  Qed.

  (** an id NOT among the grants is looked up / removed behind the prefix *)
  Lemma blk_lookup_app_notinA : forall b (bs : list (N * (aptrA * Z))), ~ In b (map fst nb) ->
    blk_lookup b (nb ++ bs) = blk_lookup b bs.
  Proof.
    intros b bs Hn. induction nb as [|[b' pq] nb' IH]; cbn; [reflexivity|].
    cbn in Hn. destruct (N.eqb_spec b' b) as [->|NE]; [exfalso; apply Hn; left; reflexivity|]. apply IH. tauto.
  Qed.
  Lemma blk_remove_app_notinA : forall b (bs : list (N * (aptrA * Z))), ~ In b (map fst nb) ->
    blk_remove b (nb ++ bs) = nb ++ blk_remove b bs.
  Proof.
    intros b bs Hn. induction nb as [|[b' pq] nb' IH]; cbn; [reflexivity|].
    cbn in Hn. destruct (N.eqb_spec b' b) as [->|NE]; [exfalso; apply Hn; left; reflexivity|]. rewrite IH by tauto. reflexivity.
  Qed.

  (** the transport at a table given as [addnbA d0] *)
  Lemma pend_okA_at : forall {A} (m : MDA A) (d0 d : DS) RNG s Q ms, pend_okA m -> d = addnbA d0 ->
    implMDA RNG (m d0) s (fun r s' RNG' ms' => Q (liftnbA r) s' RNG' ms') ms -> implMDA RNG (m d) s Q ms.
  Proof. intros A m d0 d RNG s Q ms P -> H. exact (P RNG d0 s Q ms H). Qed.

  (** the compositional part: ret / unr / liftP / modify (commuting) / bind carry the grants *)
  Lemma bindD_getDA : forall {A} (f : DS -> MDA A) d, bindD getD f d = f d d.
  Proof. intros A f d. reflexivity. Qed.
  Lemma pend_retA : forall {A} (a : A), pend_okA (retD a).
  Proof. intros A a RNG d s Q ms H. exact H. Qed.
  Lemma pend_unrA : forall {A}, pend_okA (A:=A) unrD.
  Proof. intros A RNG d s Q ms _. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_unr. Qed.
  Lemma pend_liftPA : forall {A} (m0 : Monad.M PStateA A), pend_okA (liftP m0).
  Proof.
    intros A m0 RNG d s Q ms H. unfold liftP in *. apply implMDA_bind_inv in H.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_bind; [exact H|]. intros a s' RNG' ms' H'. exact H'.
  Qed.
  Lemma pend_modifyA : forall (R : DS -> DS), (forall d, R (addnbA d) = addnbA (R d)) -> pend_okA (modifyD R).
  Proof. intros R HR RNG d s Q ms H. unfold modifyD in *. rewrite HR. exact H. Qed.
  Lemma pend_bindA : forall {A B} (m : MDA A) (g : A -> MDA B), pend_okA m -> (forall a, pend_okA (g a)) -> pend_okA (bindD m g).
  Proof.
    intros A B m g Hm Hg RNG d s Q ms H. unfold bindD in *. apply implMDA_bind_inv in H.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_bind RNG (m (addnbA d)) (fun p => g (fst p) (snd p)) s
              (fun p s' RNG' ms' => implMDA RNG' (g (fst p) (snd p)) s' Q ms') Q ms).
    - apply Hm. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono; [exact H|].
      intros [a d1] s1 RNG1 ms1 H1. cbn [fst snd liftnbA] in H1 |- *. apply (Hg a). exact H1.
    - intros p s' RNG' ms' H'. exact H'.
  Qed.

  Section Alloc.
    Variable dmalloc : Z -> Monad.M PStateA (option aptrA).
    Variable dfree : aptrA -> Monad.M PStateA unit.

    (** the frees the destructors replay: ids outside the grants only *)
    Definition avoidsA (l : list zev) : Prop :=
      Forall (fun e => match e with ZF b => ~ In b (map fst nb) | ZA _ _ => False | ZD _ => True end) l.

    Lemma replayD_addnbA : forall l, avoidsA l -> pend_okA (replayD dmalloc dfree (T:=zt) (H:=zobj) l).
    Proof.
      induction l as [|e l IH]; intros AV.
      - intros RNG d s Q ms HI. exact HI.
      - apply Forall_cons_iff in AV as [He AV]. destruct e as [b r| tk| b]; [destruct He| exact (IH AV)|].
        intros RNG d s Q ms HI. cbn [replayD] in HI |- *. rewrite bindD_getDA in HI |- *.
        rewrite d_blocks_addnbA, (blk_lookup_app_notinA b _ He). revert HI.
        destruct (blk_lookup b (d_blocks d)) as [[p q]|]; intros HI; [| exact (IH AV RNG d s Q ms HI)].
        refine (pend_bindA _ _ (pend_liftPA _) (fun _ => pend_bindA _ _ (pend_modifyA _ _) (fun _ => IH AV)) RNG d s Q ms HI).
        intros d0. rewrite d_blocks_addnbA, (blk_remove_app_notinA b _ He). destruct d0; reflexivity.
    Qed.

    (** zliftD of a frees-only entry point (no tick either) *)
    Lemma zliftD_frees_addnbA : forall {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A),
      (forall t sc cf, exists a g', m (hooksD req garb) (mkG t sc cf []) = Prog.MRet (a, g') /\ zg_tick g' = t
                                    /\ avoidsA (rev (zg_log g'))) ->
      pend_okA (ZHooksD.zliftD dmalloc dfree (T:=zt) (H:=zobj) req garb m).
    Proof.
      intros A req garb m RUN RNG d s Q ms HI. unfold ZHooksD.zliftD in HI |- *. rewrite bindD_getDA in HI |- *.
      replace (d_alloc_n (addnbA d)) with (d_alloc_n d) by (destruct d; reflexivity).
      replace (d_sched32 (addnbA d)) with (d_sched32 d) by (destruct d; reflexivity).
      replace (d_cfg (addnbA d)) with (d_cfg d) by (destruct d; reflexivity).
      destruct (RUN (d_alloc_n d) (d_sched32 d) (d_cfg d)) as (a & g' & E & Htk & AV). rewrite E in HI |- *.
      refine (pend_bindA _ _ (replayD_addnbA _ AV) (fun _ => pend_bindA _ _ (pend_modifyA _ _) (fun _ => pend_retA a))
                RNG d s Q ms HI).
      intros d0. destruct d0; reflexivity.
    Qed.

    (** the two destructors and the dispatch, over this allocator *)
    Theorem zkillD_def_addnbA : forall z ds, Forall (fun b => ~ In b (map fst nb)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.def_blksA ds) ->
      pend_okA (zkillD_def dmalloc dfree z ds).
    Proof.
      intros z ds HF. unfold zkillD_def. apply pend_bindA; [| intros _; apply pend_retA].
      apply zliftD_frees_addnbA. intros t sc cf.
      destruct (deflateEnd_log req_fa G0 ds (mkZCall [] 0 z) (mkG t sc cf [])) as [r Hr]. cbv beta. rewrite Hr.
      destruct (deflateStateCheck ds).
      - eexists _, _. split; [reflexivity|]. split; [reflexivity| constructor].
      - eexists _, _. split; [reflexivity|]. cbn [zg_tick zg_log]. split; [reflexivity|]. rewrite app_nil_r, rev_dend_freesA.
        unfold avoidsA. apply Forall_map. apply Forall_rev. exact HF.
    Qed.
    Theorem zkillD_inf_addnbA : forall z st, Forall (fun b => ~ In b (map fst nb)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.inf_blksA st) ->
      pend_okA (zkillD_inf dmalloc dfree z st).
    Proof.
      intros z st0 HF. unfold zkillD_inf. apply pend_bindA; [| intros _; apply pend_retA].
      apply zliftD_frees_addnbA. intros t sc cf.
      destruct (inflateEnd_log req_fa G0 st0 (mkZCall [] 0 z) (mkG t sc cf [])) as [r Hr]. cbv beta. rewrite Hr.
      destruct (inflateStateCheck st0).
      - eexists _, _. split; [reflexivity|]. split; [reflexivity| constructor].
      - eexists _, _. split; [reflexivity|]. cbn [zg_tick zg_log]. split; [reflexivity|]. rewrite app_nil_r, rev_iend_freesA.
        unfold avoidsA. apply Forall_map. apply Forall_rev. exact HF.
    Qed.
  End Alloc.
End PendA.
