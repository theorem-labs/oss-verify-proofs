(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

 
 
 
Section TreesF.
  Context {node : Type}.
  Variable segs : list Segment.
  Variable at_node : node -> footprint -> machine_state -> Prop.
  Variable fstep : node -> resp -> footprint -> footprint -> Prop.
  #[local] Abbreviation iF := (implF segs at_node fstep).

  Lemma implF_ebind_contP : forall {A B C} (P : A -> Prop) RNG (t : itree node (exc A)) (f : A -> itree node (exc B))
      (g : A -> itree node (exc C)) (Q1 : exc B -> footprint -> machine_state -> Prop)
      (Q : exc C -> footprint -> machine_state -> Prop) ms,
    ZcLift.leaves (ZcLift.eP P) t ->
    iF RNG (ebind t f) Q1 ms ->
    (forall a RNG' ms', P a -> iF RNG' (f a) Q1 ms' -> iF RNG' (g a) Q ms') ->
    (forall RNG' ms', Q1 Unr RNG' ms' -> Q Unr RNG' ms') ->
    iF RNG (ebind t g) Q ms.
  Proof.
    intros A B C P RNG t. revert RNG. induction t as [r|n k IH]; intros RNG f g Q1 Q ms LV H K U.
    - destruct r as [|a]; cbn in LV, H |- *.
      + eapply evtF_mono; [exact H|]. intros ms' H'. exact (U _ _ H').
      + exact (K a RNG ms LV H).
    - cbn in LV, H |- *. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. exact (IH rsp RNG' f g Q1 Q _ (LV rsp) (Hk rsp RNG' HF) K U).
  Qed.

  Lemma implF_ebind_assoc_r : forall {A B C} RNG (t : itree node (exc A)) (f : A -> itree node (exc B))
      (g : B -> itree node (exc C)) (Q : exc C -> footprint -> machine_state -> Prop) ms,
    iF RNG (ebind (ebind t f) g) Q ms -> iF RNG (ebind t (fun a => ebind (f a) g)) Q ms.
  Proof.
    intros A B C RNG t. revert RNG. induction t as [r|n k IH]; intros RNG f g Q ms H.
    - destruct r as [|a]; cbn in H |- *; exact H.
    - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. exact (IH rsp RNG' f g Q _ (Hk rsp RNG' HF)).
  Qed.

  Lemma implF_ebind_assoc_l : forall {A B C} RNG (t : itree node (exc A)) (f : A -> itree node (exc B))
      (g : B -> itree node (exc C)) (Q : exc C -> footprint -> machine_state -> Prop) ms,
    iF RNG (ebind t (fun a => ebind (f a) g)) Q ms -> iF RNG (ebind (ebind t f) g) Q ms.
  Proof.
    intros A B C RNG t. revert RNG. induction t as [r|n k IH]; intros RNG f g Q ms H.
    - destruct r as [|a]; cbn in H |- *; exact H.
    - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. exact (IH rsp RNG' f g Q _ (Hk rsp RNG' HF)).
  Qed.
End TreesF.

 
 
 
Section MDF.
  Context {St ptr TT HH : Type}.
  Variable segs : list Segment.
  Variable at_node : node -> footprint -> machine_state -> Prop.
  Variable fstep : node -> resp -> footprint -> footprint -> Prop.
  #[local] Abbreviation MDX := (MD St ptr TT HH).
  #[local] Abbreviation DSX := (dstate ptr TT HH).

  

  Definition implMF {A} (RNG : footprint) (c : Monad.M St A) (s : St)
      (Q : A -> St -> footprint -> machine_state -> Prop) (ms : machine_state) : Prop :=
    implF segs at_node fstep RNG (c s) (epostF (fun p RNG' => Q (fst p) (snd p) RNG')) ms.

   
  Lemma implMF_evt : forall {A} RNG (c : Monad.M St A) s (Q : A -> St -> footprint -> machine_state -> Prop)
      (P : machine_state -> Prop) ms,
    evtF segs RNG P ms -> (forall ms', P ms' -> implMF RNG c s Q ms') -> implMF RNG c s Q ms.
  Proof. intros A RNG c s Q P ms H K. unfold implMF in *. eapply implF_evtF; [exact H| exact K]. Qed.

  Lemma implMF_bind_contP : forall {A B C} (P : A -> DSX -> Prop) RNG (m : MDX A) (f : A -> MDX B) (g : A -> MDX C)
      d s (Q1 : B * DSX -> St -> footprint -> machine_state -> Prop)
      (Q : C * DSX -> St -> footprint -> machine_state -> Prop) ms,
    ZcLift.mleaves P m d ->
    implMF RNG (bindD m f d) s Q1 ms ->
    (forall a d' s' RNG' ms', P a d' -> implMF RNG' (f a d') s' Q1 ms' -> implMF RNG' (g a d') s' Q ms') ->
    implMF RNG (bindD m g d) s Q ms.
  Proof.
    intros A B C P RNG m f g d s Q1 Q ms LV H K. unfold implMF, bindD, mbind in *.
    eapply implF_ebind_contP; [exact (LV s)| exact H| |].
    - intros [[a d'] s'] RNG' ms' HP H'. cbn in HP, H' |- *. exact (K a d' s' RNG' ms' HP H').
    - intros RNG' ms' _. exact I.
  Qed.

  Lemma implMF_assoc_r : forall {A B C} RNG (m : MDX A) (f : A -> MDX B) (g : B -> MDX C) d s
      (Q : C * DSX -> St -> footprint -> machine_state -> Prop) ms,
    implMF RNG (bindD (bindD m f) g d) s Q ms -> implMF RNG (bindD m (fun a => bindD (f a) g) d) s Q ms.
  Proof.
    intros A B C RNG m f g d s Q ms H. unfold implMF, bindD, mbind in *.
    exact (implF_ebind_assoc_r segs at_node fstep RNG (m d s) (fun p => f (fst (fst p)) (snd (fst p)) (snd p))
             (fun p => g (fst (fst p)) (snd (fst p)) (snd p)) _ _ H).
  Qed.

  Lemma implMF_assoc_l : forall {A B C} RNG (m : MDX A) (f : A -> MDX B) (g : B -> MDX C) d s
      (Q : C * DSX -> St -> footprint -> machine_state -> Prop) ms,
    implMF RNG (bindD m (fun a => bindD (f a) g) d) s Q ms -> implMF RNG (bindD (bindD m f) g d) s Q ms.
  Proof.
    intros A B C RNG m f g d s Q ms H. unfold implMF, bindD, mbind in *.
    exact (implF_ebind_assoc_l segs at_node fstep RNG (m d s) (fun p => f (fst (fst p)) (snd (fst p)) (snd p))
             (fun p => g (fst (fst p)) (snd (fst p)) (snd p)) _ _ H).
  Qed.

   
  Lemma implMF_liftP_d : forall {A B C} RNG (m : Monad.M St A) (f : A -> MDX B) (g : A -> MDX C) d1 d2 s
      (Q1 : B * DSX -> St -> footprint -> machine_state -> Prop)
      (Q : C * DSX -> St -> footprint -> machine_state -> Prop) ms,
    implMF RNG (bindD (liftP m) f d1) s Q1 ms ->
    (forall a s' RNG' ms', implMF RNG' (f a d1) s' Q1 ms' -> implMF RNG' (g a d2) s' Q ms') ->
    implMF RNG (bindD (liftP m) g d2) s Q ms.
  Proof.
    intros A B C RNG m f g d1 d2 s Q1 Q ms H K. unfold implMF, bindD, liftP, mbind in *.
    apply (implF_ebind_assoc_r segs at_node fstep RNG (m s) (fun p => Ret (Ok ((fst p, d1), snd p)))
             (fun p => f (fst (fst p)) (snd (fst p)) (snd p))) in H.
    apply (implF_ebind_assoc_l segs at_node fstep RNG (m s) (fun p => Ret (Ok ((fst p, d2), snd p)))
             (fun p => g (fst (fst p)) (snd (fst p)) (snd p))).
    eapply implF_ebind_contP; [apply (ZcLift.leaves_true (m s))| exact H| |].
    - intros [a s'] RNG' ms' _ H'. cbn in H' |- *. exact (K a s' RNG' ms' H').
    - intros RNG' ms' _. exact I.
  Qed.

   
  Lemma implMF_get_l : forall {B} RNG (g : DSX -> MDX B) d s (Q : B * DSX -> St -> footprint -> machine_state -> Prop) ms,
    implMF RNG (g d d) s Q ms -> implMF RNG (bindD getD g d) s Q ms.
  Proof. intros B RNG g d s Q ms H0. exact H0. Qed.
  Lemma implMF_get_r : forall {B} RNG (g : DSX -> MDX B) d s (Q : B * DSX -> St -> footprint -> machine_state -> Prop) ms,
    implMF RNG (bindD getD g d) s Q ms -> implMF RNG (g d d) s Q ms.
  Proof. intros B RNG g d s Q ms H0. exact H0. Qed.
  Lemma implMF_modify_l : forall {B} RNG f (g : unit -> MDX B) d s
      (Q : B * DSX -> St -> footprint -> machine_state -> Prop) ms,
    implMF RNG (g tt (f d)) s Q ms -> implMF RNG (bindD (modifyD f) g d) s Q ms.
  Proof. intros B RNG f g d s Q ms H0. exact H0. Qed.
  Lemma implMF_modify_r : forall {B} RNG f (g : unit -> MDX B) d s
      (Q : B * DSX -> St -> footprint -> machine_state -> Prop) ms,
    implMF RNG (bindD (modifyD f) g d) s Q ms -> implMF RNG (g tt (f d)) s Q ms.
  Proof. intros B RNG f g d s Q ms H0. exact H0. Qed.
  Lemma implMF_unr_bind : forall {A B} RNG (g : A -> MDX B) d s
      (Q : B * DSX -> St -> footprint -> machine_state -> Prop) ms,
    implMF RNG (bindD unrD g d) s Q ms.
  Proof. intros A B RNG g d s Q ms. unfold implMF, bindD, unrD, mbind, munr. cbn. apply evtF_done. exact I. Qed.
   
  Lemma implMF_retD : forall {A} RNG (a : A) (d : DSX) s (Q : A * DSX -> St -> footprint -> machine_state -> Prop) ms,
    evtF segs RNG (Q (a, d) s RNG) ms <-> implMF RNG (retD a d) s Q ms.
  Proof. intros A RNG a d s Q ms. split; intros H0; exact H0. Qed.

   
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation RP := (replayD dmalloc dfree).

   
  Lemma replayD_appF : forall l1 l2 {B} RNG (k : unit -> MDX B) d s
      (Q : B * DSX -> St -> footprint -> machine_state -> Prop) ms,
    implMF RNG (bindD (RP l1) (fun _ => bindD (RP l2) k) d) s Q ms ->
    implMF RNG (bindD (RP (l1 ++ l2)) k d) s Q ms.
  Proof.
    induction l1 as [|e l1 IH]; intros l2 B RNG k d s Q ms H0.
    - exact H0.
    - destruct e as [b req|tk|b]; cbn [replayD app] in H0 |- *.
      + apply implMF_assoc_l. apply implMF_assoc_r in H0.
        eapply implMF_bind_contP; [apply ZcLift.mleaves_liftP| exact H0|].
        intros r d' s' RNG' ms' -> H'. destruct r as [p|]; cbv beta iota in H' |- *; [| apply implMF_unr_bind].
        unfold modify in H' |- *.
        apply implMF_assoc_r in H'. apply implMF_modify_r in H'.
        apply implMF_assoc_l. apply implMF_modify_l. apply IH. exact H'.
      + apply IH. exact H0.
      + apply implMF_assoc_l. apply implMF_get_l. apply implMF_assoc_r in H0. apply implMF_get_r in H0.
        cbv beta in H0 |- *.
        destruct (blk_lookup b (d_blocks d)) as [[p n]|]; cbv beta iota in H0 |- *.
        * apply implMF_assoc_l. apply implMF_assoc_r in H0.
          eapply implMF_bind_contP; [apply ZcLift.mleaves_liftP| exact H0|].
          intros u d' s' RNG' ms' -> H'. unfold modify in H' |- *.
          apply implMF_assoc_r in H'. apply implMF_modify_r in H'.
          apply implMF_assoc_l. apply implMF_modify_l. apply IH. exact H'.
        * apply IH. exact H0.
  Qed.

   
  Lemma replayD_tblF : forall l (T X : list (N * (ptr * Z))) {B} RNG (k : unit -> MDX B) (d : DSX) s
      (Q : B * DSX -> St -> footprint -> machine_state -> Prop) ms,
    ZcLift.frees_ok l (map fst T) ->
    implMF RNG (bindD (RP l) (fun u => bindD (modifyD (fun d' => sd_blocks d' (d_blocks d' ++ X))) (fun _ => k u))
                  (sd_blocks d T)) s Q ms ->
    implMF RNG (bindD (RP l) k (sd_blocks d (T ++ X))) s Q ms.
  Proof.
    induction l as [|e l IH]; intros T X B RNG k d s Q ms HF H0.
    - change (implMF RNG (bindD (modifyD (fun d' => sd_blocks d' (d_blocks d' ++ X))) (fun _ => k tt) (sd_blocks d T))
                s Q ms) in H0.
      apply implMF_modify_r in H0.
      change (implMF RNG (k tt (sd_blocks (sd_blocks d T) (d_blocks (sd_blocks d T) ++ X))) s Q ms) in H0.
      rewrite ZcLift.d_blocks_sdb, ZcLift.sd_blocks_twice in H0. exact H0.
    - destruct e as [b req|tk|b]; cbn [replayD ZcLift.frees_ok] in HF, H0 |- *.
      + apply implMF_assoc_l. apply implMF_assoc_r in H0.
        eapply implMF_liftP_d; [exact H0|]. intros r s' RNG' ms' H'.
        destruct r as [p|]; cbv beta iota in H' |- *; [| apply implMF_unr_bind].
        unfold modify in H' |- *.
        apply implMF_assoc_r in H'. apply implMF_modify_r in H'.
        apply implMF_assoc_l. apply implMF_modify_l.
        rewrite ZcLift.d_blocks_sdb, ZcLift.sd_blocks_twice in H' |- *.
        change ((b, (p, req)) :: T ++ X) with (((b, (p, req)) :: T) ++ X).
        apply (IH ((b, (p, req)) :: T) X B RNG' k d); [exact HF| exact H'].
      + apply IH; [exact HF| exact H0].
      + destruct HF as [HI HF].
        apply implMF_assoc_l. apply implMF_get_l. apply implMF_assoc_r in H0. apply implMF_get_r in H0.
        cbv beta in H0 |- *. rewrite ZcLift.d_blocks_sdb in H0 |- *.
        destruct (ZcLift.blk_lookup_app_in b T X HI) as [EL [[p n] ES]]. rewrite EL. rewrite ES in H0 |- *.
        cbv beta iota in H0 |- *.
        apply implMF_assoc_l. apply implMF_assoc_r in H0.
        eapply implMF_liftP_d; [exact H0|]. intros u s' RNG' ms' H'. unfold modify in H' |- *.
        apply implMF_assoc_r in H'. apply implMF_modify_r in H'.
        apply implMF_assoc_l. apply implMF_modify_l.
        rewrite !ZcLift.d_blocks_sdb, !ZcLift.sd_blocks_twice in H' |- *.
        destruct (ZcLift.blk_remove_app_in b T X HI) as [ER EM]. rewrite ER.
        apply IH; [rewrite EM; exact HF| exact H'].
  Qed.
End MDF.

 
 
 
Section ZliftSKitF.
  Context {St ptr : Type}.
  Variable segs : list Segment.
  Variable at_node : node -> footprint -> machine_state -> Prop.
  Variable fstep : node -> resp -> footprint -> footprint -> Prop.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation GH := (gzhooks zgS).
  #[local] Abbreviation iMF := (implMF segs at_node fstep).
  #[local] Abbreviation zexit := ZliftSKitP.zexit.

   
  Definition zliftS_unfoldF_stmt : Prop :=
    forall RNG A garb (m : GH -> SM zgS A) (d : DS) (a : A) (g : zgS) (s : St)
           (Q : A * DS -> St -> footprint -> machine_state -> Prop) (ms : machine_state),
      m (hooksS garb) (gs0 d) = Prog.MRet (a, g) ->
      (iMF RNG (zliftS dmalloc dfree garb m d) s Q ms <->
       iMF RNG (bindD (replayD dmalloc dfree (rev (gs_log g))) (fun _ => bindD (modifyD (zexit g)) (fun _ => retD a)) d)
         s Q ms).

   
  Definition zliftS_retF_stmt : Prop :=
    forall RNG A garb (a : A) (d : DS) (s : St) (Q : A * DS -> St -> footprint -> machine_state -> Prop)
           (ms : machine_state),
      iMF RNG (zliftS dmalloc dfree garb (fun _ => ZIface.sret a) d) s Q ms <-> iMF RNG (retD a d) s Q ms.

  

  Definition zliftS_seqF_stmt : Prop :=
    forall RNG A B garb (m1 : GH -> SM zgS A) (m2 : A -> GH -> SM zgS B) (d : DS)
           (a1 : A) (t1 : Z) (s1 : SysState.sysS) (e1 : Z) (l1 : list zev)
           (a2 : B) (t2 : Z) (s2 : SysState.sysS) (e2 : Z) (l2 : list zev) (s : St)
           (Q1 : A * DS -> St -> footprint -> machine_state -> Prop)
           (Q : B * DS -> St -> footprint -> machine_state -> Prop) (ms : machine_state),
      m1 (hooksS garb) (gs0 d) = Prog.MRet (a1, mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l1) ->
      (forall l, m2 a1 (hooksS garb) (mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l)
                 = Prog.MRet (a2, mkGS t2 (d_sched32 d) (d_cfg d) s2 e2 (l2 ++ l))) ->
      iMF RNG (zliftS dmalloc dfree garb m1 d) s Q1 ms ->
      (forall d1 s1' RNG1 ms1, Q1 (a1, d1) s1' RNG1 ms1 -> iMF RNG1 (zliftS dmalloc dfree garb (m2 a1) d1) s1' Q ms1) ->
      iMF RNG (zliftS dmalloc dfree garb (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) s Q ms.

   
  Definition zliftS_tblF_stmt : Prop :=
    forall RNG A garb (m : GH -> SM zgS A) (d : DS) (a : A) (g : zgS) (s : St)
           (Q : A * DS -> St -> footprint -> machine_state -> Prop) (ms : machine_state),
      m (hooksS garb) (gs0 d) = Prog.MRet (a, g) ->
      ZcLift.frees_ok (rev (gs_log g)) [] ->
      iMF RNG (zliftS dmalloc dfree garb m (sd_blocks d [])) s
        (fun r s' RNG' ms' => Q (fst r, sd_blocks (snd r) (d_blocks (snd r) ++ d_blocks d)) s' RNG' ms') ms ->
      iMF RNG (zliftS dmalloc dfree garb m d) s Q ms.

   
  Definition zliftS_of_zcF_stmt : Prop :=
    forall RNG A garb (mz : forall G, ZIface.zhooks G -> SM G A) (d : DS) (a : A) (gz : zghost)
           (gs : zgS) (s : St) (Q : A * DS -> St -> footprint -> machine_state -> Prop) (ms : machine_state),
      mz zghost (hooksD req_zc garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, gz) ->
      mz zgS (gh_z (hooksS garb)) (gs0 d) = Prog.MRet (a, gs) ->
      gs_log gs = zg_log gz -> gs_tick gs = zg_tick gz -> gs_sys gs = zt_sys (d_t d) ->
      gs_errno gs = (if has_deny (zg_log gz) then ENOMEM else zt_errno (d_t d)) ->
      iMF RNG (zliftZC dmalloc dfree req_zc garb (mz zghost) d) s Q ms ->
      iMF RNG (zliftS dmalloc dfree garb (fun hk => mz zgS (gh_z hk)) d) s Q ms.
End ZliftSKitF.

 
 
 
Section ZliftSKitFProofs.
  Context {St ptr : Type}.
  Variable segs : list Segment.
  Variable at_node : node -> footprint -> machine_state -> Prop.
  Variable fstep : node -> resp -> footprint -> footprint -> Prop.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation iMF := (implMF segs at_node fstep).
  #[local] Abbreviation zexit := ZliftSKitP.zexit.

  Lemma zliftS_unfoldF : @zliftS_unfoldF_stmt St ptr segs at_node fstep dmalloc dfree.
  Proof.
    intros RNG A garb m d a g s Q ms E. unfold zliftS. split; intros H0.
    - apply implMF_get_r in H0. cbv beta in H0. rewrite E in H0. exact H0.
    - apply implMF_get_l. cbv beta. rewrite E. exact H0.
  Qed.

  Lemma zliftS_retF : @zliftS_retF_stmt St ptr segs at_node fstep dmalloc dfree.
  Proof.
    intros RNG A garb a d s Q ms.
    rewrite (zliftS_unfoldF RNG A garb (fun _ => ZIface.sret a) d a (gs0 d) s Q ms eq_refl).
    cbn [gs_log gs0 rev replayD]. split; intros H.
    - change (iMF RNG (bindD (modifyD (zexit (gs0 d))) (fun _ => retD a) d) s Q ms) in H.
      apply implMF_modify_r in H. rewrite ZliftSKitP.zexit_gs0 in H. exact H.
    - change (iMF RNG (bindD (modifyD (zexit (gs0 d))) (fun _ => retD a) d) s Q ms).
      apply implMF_modify_l. rewrite ZliftSKitP.zexit_gs0. exact H.
  Qed.

   
  Lemma replayD_zexitF : forall l {A} RNG (a : A) (g1 g2 : zgS) (d : DS) s
      (Q : A * DS -> St -> footprint -> machine_state -> Prop) ms,
    iMF RNG (bindD (replayD dmalloc dfree l) (fun _ => bindD (modifyD (zexit g2)) (fun _ => retD a)) (zexit g1 d)) s Q ms ->
    iMF RNG (bindD (replayD dmalloc dfree l) (fun _ => bindD (modifyD (zexit g2)) (fun _ => retD a)) d) s Q ms.
  Proof.
    induction l as [|e l IH]; intros A RNG a g1 g2 d s Q ms H0.
    - exact H0.
    - destruct e as [b req|tk|b]; cbn [replayD] in H0 |- *.
      + apply implMF_assoc_l. apply implMF_assoc_r in H0.
        eapply implMF_liftP_d; [exact H0|]. intros r s' RNG' ms' H'.
        destruct r as [p|]; cbv beta iota in H' |- *; [| apply implMF_unr_bind].
        unfold modify in H' |- *.
        apply implMF_assoc_r in H'. apply implMF_modify_r in H'.
        apply implMF_assoc_l. apply implMF_modify_l. apply (IH A RNG' a g1 g2). exact H'.
      + apply (IH A RNG a g1 g2). exact H0.
      + apply implMF_assoc_l. apply implMF_get_l. apply implMF_assoc_r in H0.
        apply implMF_get_r in H0. cbv beta in H0 |- *.
        replace (d_blocks (zexit g1 d)) with (d_blocks d) in H0 by reflexivity.
        destruct (blk_lookup b (d_blocks d)) as [[p n]|]; cbv beta iota in H0 |- *.
        * apply implMF_assoc_l. apply implMF_assoc_r in H0.
          eapply implMF_liftP_d; [exact H0|]. intros u s' RNG' ms' H'. unfold modify in H' |- *.
          apply implMF_assoc_r in H'. apply implMF_modify_r in H'.
          apply implMF_assoc_l. apply implMF_modify_l. apply (IH A RNG' a g1 g2). exact H'.
        * apply (IH A RNG a g1 g2). exact H0.
  Qed.

  Lemma zliftS_seqF : @zliftS_seqF_stmt St ptr segs at_node fstep dmalloc dfree.
  Proof.
    intros RNG A B garb m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 s Q1 Q ms E1 E2 H1 HC.
    assert (E : (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) (hooksS garb) (gs0 d)
                = Prog.MRet (a2, mkGS t2 (d_sched32 d) (d_cfg d) s2 e2 (l2 ++ l1))).
    { cbv beta. unfold ZIface.sbind. rewrite E1. cbn [Prog.mbind fst snd]. exact (E2 l1). }
    apply (proj2 (zliftS_unfoldF RNG B garb _ d a2 _ s Q ms E)). cbn [gs_log]. rewrite rev_app_distr.
    apply replayD_appF.
    apply (proj1 (zliftS_unfoldF RNG A garb m1 d a1 _ s Q1 ms E1)) in H1. cbn [gs_log] in H1.
    eapply implMF_bind_contP; [apply ZcLift.replayD_leaves| exact H1|].
    intros u D' s' RNG' ms' (S1 & S2 & S3) H'.
    apply implMF_modify_r in H'.
    assert (HE : evtF segs RNG' (Q1 (a1, zexit (mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l1) D') s' RNG') ms') by exact H'.
    eapply implMF_evt; [exact HE|]. intros ms1 HQ.
    specialize (HC _ _ _ _ HQ).
    assert (E2' : m2 a1 (hooksS garb) (gs0 (zexit (mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l1) D'))
                  = Prog.MRet (a2, mkGS t2 (d_sched32 d) (d_cfg d) s2 e2 l2)).
    { pose proof (E2 []) as E20. rewrite app_nil_r in E20.
      change (gs0 (zexit (mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l1) D'))
        with (mkGS t1 (d_sched32 D') (d_cfg D') s1 e1 []).
      rewrite S1, S2. exact E20. }
    apply (proj1 (zliftS_unfoldF RNG' B garb (m2 a1) _ _ _ s' Q ms1 E2')) in HC.
    apply (replayD_zexitF (rev l2) RNG' a2 (mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l1)
             (mkGS t2 (d_sched32 d) (d_cfg d) s2 e2 (l2 ++ l1)) D').
    exact HC.
  Qed.

  Lemma zliftS_tblF : @zliftS_tblF_stmt St ptr segs at_node fstep dmalloc dfree.
  Proof.
    intros RNG A garb m d a g s Q ms E HF H.
    assert (E0 : m (hooksS garb) (gs0 (sd_blocks d [])) = Prog.MRet (a, g)) by (destruct d; exact E).
    apply (proj1 (zliftS_unfoldF RNG A garb m (sd_blocks d []) a g s _ ms E0)) in H.
    apply (proj2 (zliftS_unfoldF RNG A garb m d a g s Q ms E)).
    rewrite <- (ZcLift.sd_blocks_self d) at 1.
    apply (replayD_tblF segs at_node fstep dmalloc dfree (rev (gs_log g)) [] (d_blocks d) RNG
             (fun _ => bindD (modifyD (zexit g)) (fun _ => retD a)) d s Q ms HF).
    eapply implMF_bind_contP; [apply ZcLift.replayD_leaves| exact H|].
    intros u D' s' RNG' ms' _ H'.
    apply implMF_modify_l. apply implMF_modify_l. apply implMF_modify_r in H'.
    replace (zexit g (sd_blocks D' (d_blocks D' ++ d_blocks d)))
      with (sd_blocks (zexit g D') (d_blocks (zexit g D') ++ d_blocks d)) by (destruct D'; reflexivity).
    exact H'.
  Qed.

  Lemma zliftS_of_zcF : @zliftS_of_zcF_stmt St ptr segs at_node fstep dmalloc dfree.
  Proof.
    intros RNG A garb mz d a gz gs s Q ms Ez Es HL HT HS HE H.
    apply (proj2 (zliftS_unfoldF RNG A garb (fun hk => mz zgS (gh_z hk)) d a gs s Q ms Es)).
    unfold zliftZC in H. apply implMF_get_r in H. cbv beta in H. rewrite Ez in H.
    rewrite HL.
    eapply implMF_bind_contP; [apply (ZHooksSFacts.replayD_leaves_t dmalloc dfree)| exact H|].
    intros u D' s' RNG' ms' DT H'.
    unfold modify in H'. apply implMF_modify_r in H'.
    apply implMF_modify_l.
    replace (zexit gs D') with
      (if has_deny (zg_log gz) then sd_t (sd_alloc_n D' (zg_tick gz)) (zt_set_errno (d_t (sd_alloc_n D' (zg_tick gz))) ENOMEM)
       else sd_alloc_n D' (zg_tick gz)).
    - destruct (has_deny (zg_log gz)); cbv beta iota in H' |- *.
      + unfold modify in H'. apply implMF_modify_r in H'. exact H'.
      + exact H'.
    - unfold ZliftSKitP.zexit. rewrite HS, HE, HT, <- DT. destruct (has_deny (zg_log gz)).
      + rewrite ZliftSKitP.zt_sys_same_errno, ZliftSKitP.sd_t_alloc_comm. reflexivity.
      + rewrite ZliftSKitP.zt_eta2, ZliftSKitP.sd_t_self. reflexivity.
  Qed.
End ZliftSKitFProofs.
