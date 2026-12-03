(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksSFacts.    
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

Section ZliftSKit.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation GH := (gzhooks zgS).

   
  Definition zexit (g : zgS) (d0 : DS) : DS :=
    sd_alloc_n (sd_t d0 (zt_set_errno (zt_set_sys (d_t d0) (gs_sys g)) (gs_errno g))) (gs_tick g).

   
  Definition zliftS_gs0_stmt : Prop :=
    forall A garb (m : GH -> SM zgS A) (d : DS),
      zliftS dmalloc dfree garb m d
      = (match m (hooksS garb) (gs0 d) with
         | Prog.MRet (a, g) =>
             bindD (replayD dmalloc dfree (rev (gs_log g))) (fun _ => bindD (modifyD (zexit g)) (fun _ => retD a))
         | _ => unrD
         end) d.

   
  Definition zexit_gs0_stmt : Prop := forall d : DS, zexit (gs0 d) d = d.

   
  Definition zliftS_unfold_stmt : Prop :=
    forall (segs : list Segment) A garb (m : GH -> SM zgS A) (d : DS) (a : A) (g : zgS) (s : St)
           (Q : A * DS -> St -> machine_state -> Prop) (ms : machine_state),
      m (hooksS garb) (gs0 d) = Prog.MRet (a, g) ->
      (implM segs (zliftS dmalloc dfree garb m d) s Q ms <->
       implM segs (bindD (replayD dmalloc dfree (rev (gs_log g))) (fun _ => bindD (modifyD (zexit g)) (fun _ => retD a)) d)
         s Q ms).

   
  Definition zliftS_ret_stmt : Prop :=
    forall (segs : list Segment) A garb (a : A) (d : DS) (s : St) (Q : A * DS -> St -> machine_state -> Prop)
           (ms : machine_state),
      implM segs (zliftS dmalloc dfree garb (fun _ => ZIface.sret a) d) s Q ms <-> implM segs (retD a d) s Q ms.

  

  Definition zliftS_seq_stmt : Prop :=
    forall (segs : list Segment) A B garb (m1 : GH -> SM zgS A) (m2 : A -> GH -> SM zgS B) (d : DS)
           (a1 : A) (t1 : Z) (s1 : SysState.sysS) (e1 : Z) (l1 : list zev)
           (a2 : B) (t2 : Z) (s2 : SysState.sysS) (e2 : Z) (l2 : list zev) (s : St)
           (Q1 : A * DS -> St -> machine_state -> Prop) (Q : B * DS -> St -> machine_state -> Prop) (ms : machine_state),
      m1 (hooksS garb) (gs0 d) = Prog.MRet (a1, mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l1) ->
      (forall l, m2 a1 (hooksS garb) (mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l)
                 = Prog.MRet (a2, mkGS t2 (d_sched32 d) (d_cfg d) s2 e2 (l2 ++ l))) ->
      implM segs (zliftS dmalloc dfree garb m1 d) s Q1 ms ->
      (forall d1 s1' ms1, Q1 (a1, d1) s1' ms1 -> implM segs (zliftS dmalloc dfree garb (m2 a1) d1) s1' Q ms1) ->
      implM segs (zliftS dmalloc dfree garb (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) s Q ms.

   
  Definition zliftS_tbl_stmt : Prop :=
    forall (segs : list Segment) A garb (m : GH -> SM zgS A) (d : DS) (a : A) (g : zgS) (s : St)
           (Q : A * DS -> St -> machine_state -> Prop) (ms : machine_state),
      m (hooksS garb) (gs0 d) = Prog.MRet (a, g) ->
      ZcLift.frees_ok (rev (gs_log g)) [] ->
      implM segs (zliftS dmalloc dfree garb m (sd_blocks d [])) s
        (fun r s' ms' => Q (fst r, sd_blocks (snd r) (d_blocks (snd r) ++ d_blocks d)) s' ms') ms ->
      implM segs (zliftS dmalloc dfree garb m d) s Q ms.
End ZliftSKit.

 
Section ZliftSKitProofs.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr zt zobj).

  Lemma zliftS_gs0 : @zliftS_gs0_stmt St ptr dmalloc dfree.
  Proof. intros A garb m d. reflexivity. Qed.

  Lemma zexit_gs0 : @zexit_gs0_stmt ptr.
  Proof. intros d. destruct d. destruct d_t. reflexivity. Qed.

  Lemma zliftS_unfold : @zliftS_unfold_stmt St ptr dmalloc dfree.
  Proof.
    intros segs A garb m d a g s Q ms E. unfold zliftS. split; intros H0.
    - apply ZcLift.implMD_get_r in H0. cbv beta in H0. rewrite E in H0. exact H0.
    - apply ZcLift.implMD_get_l. cbv beta. rewrite E. exact H0.
  Qed.

  Lemma zliftS_ret : @zliftS_ret_stmt St ptr dmalloc dfree.
  Proof.
    intros segs A garb a d s Q ms.
    rewrite (zliftS_unfold segs A garb (fun _ => ZIface.sret a) d a (gs0 d) s Q ms eq_refl).
    cbn [gs_log gs0 rev replayD]. split; intros H.
    - change (implM segs (bindD (modifyD (zexit (gs0 d))) (fun _ => retD a) d) s Q ms) in H.
      apply ZcLift.implMD_modify_r in H. rewrite zexit_gs0 in H. exact H.
    - change (implM segs (bindD (modifyD (zexit (gs0 d))) (fun _ => retD a) d) s Q ms).
      apply ZcLift.implMD_modify_l. rewrite zexit_gs0. exact H.
  Qed.

   
  Lemma replayD_zexit : forall (segs : list Segment) l {A} (a : A) (g1 g2 : zgS) (d : DS) s Q ms,
    implM segs (bindD (replayD dmalloc dfree l) (fun _ => bindD (modifyD (zexit g2)) (fun _ => retD a)) (zexit g1 d)) s Q ms ->
    implM segs (bindD (replayD dmalloc dfree l) (fun _ => bindD (modifyD (zexit g2)) (fun _ => retD a)) d) s Q ms.
  Proof.
    intros segs. induction l as [|e l IH]; intros A a g1 g2 d s Q ms H0.
    - exact H0.
    - destruct e as [b req|tk|b]; cbn [replayD] in H0 |- *.
      + apply ZcLift.implMD_assoc_l. apply ZcLift.implMD_assoc_r in H0.
        eapply ZcLift.implMD_liftP_d; [exact H0|]. intros r s' ms' H'.
        destruct r as [p|]; cbv beta iota in H' |- *; [| apply ZcLift.implMD_unr_bind].
        unfold modify in H' |- *.
        apply ZcLift.implMD_assoc_r in H'. apply ZcLift.implMD_modify_r in H'.
        apply ZcLift.implMD_assoc_l. apply ZcLift.implMD_modify_l. apply (IH A a g1 g2). exact H'.
      + apply (IH A a g1 g2). exact H0.
      + apply ZcLift.implMD_assoc_l. apply ZcLift.implMD_get_l. apply ZcLift.implMD_assoc_r in H0.
        apply ZcLift.implMD_get_r in H0. cbv beta in H0 |- *.
        replace (d_blocks (zexit g1 d)) with (d_blocks d) in H0 by reflexivity.
        destruct (blk_lookup b (d_blocks d)) as [[p n]|]; cbv beta iota in H0 |- *.
        * apply ZcLift.implMD_assoc_l. apply ZcLift.implMD_assoc_r in H0.
          eapply ZcLift.implMD_liftP_d; [exact H0|]. intros u s' ms' H'. unfold modify in H' |- *.
          apply ZcLift.implMD_assoc_r in H'. apply ZcLift.implMD_modify_r in H'.
          apply ZcLift.implMD_assoc_l. apply ZcLift.implMD_modify_l. apply (IH A a g1 g2). exact H'.
        * apply (IH A a g1 g2). exact H0.
  Qed.

  Lemma zliftS_seq : @zliftS_seq_stmt St ptr dmalloc dfree.
  Proof.
    intros segs A B garb m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 s Q1 Q ms E1 E2 H1 HC.
    assert (E : (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) (hooksS garb) (gs0 d)
                = Prog.MRet (a2, mkGS t2 (d_sched32 d) (d_cfg d) s2 e2 (l2 ++ l1))).
    { cbv beta. unfold ZIface.sbind. rewrite E1. cbn [Prog.mbind fst snd]. exact (E2 l1). }
    apply (proj2 (zliftS_unfold segs B garb _ d a2 _ s Q ms E)). cbn [gs_log]. rewrite rev_app_distr.
    apply ZcLift.replayD_app.
    apply (proj1 (zliftS_unfold segs A garb m1 d a1 _ s Q1 ms E1)) in H1. cbn [gs_log] in H1.
    eapply ZcLift.implMD_bind_contP; [apply ZcLift.replayD_leaves| exact H1|].
    intros u D' s' ms' (S1 & S2 & S3) H'.
    apply ZcLift.implMD_modify_r in H'.
    assert (HE : evt segs (Q1 (a1, zexit (mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l1) D') s') ms') by exact H'.
    eapply implM_evt; [exact HE|]. intros ms1 HQ.
    specialize (HC _ _ _ HQ).
    assert (E2' : m2 a1 (hooksS garb) (gs0 (zexit (mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l1) D'))
                  = Prog.MRet (a2, mkGS t2 (d_sched32 d) (d_cfg d) s2 e2 l2)).
    { pose proof (E2 []) as E20. rewrite app_nil_r in E20.
      change (gs0 (zexit (mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l1) D'))
        with (mkGS t1 (d_sched32 D') (d_cfg D') s1 e1 []).
      rewrite S1, S2. exact E20. }
    apply (proj1 (zliftS_unfold segs B garb (m2 a1) _ _ _ s' Q ms1 E2')) in HC.
    apply (replayD_zexit segs (rev l2) a2 (mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l1)
             (mkGS t2 (d_sched32 d) (d_cfg d) s2 e2 (l2 ++ l1)) D').
    exact HC.
  Qed.

  Lemma zliftS_tbl : @zliftS_tbl_stmt St ptr dmalloc dfree.
  Proof.
    intros segs A garb m d a g s Q ms E HF H.
    assert (E0 : m (hooksS garb) (gs0 (sd_blocks d [])) = Prog.MRet (a, g)) by (destruct d; exact E).
    apply (proj1 (zliftS_unfold segs A garb m (sd_blocks d []) a g s _ ms E0)) in H.
    apply (proj2 (zliftS_unfold segs A garb m d a g s Q ms E)).
    rewrite <- (ZcLift.sd_blocks_self d) at 1.
    apply (ZcLift.replayD_tbl segs dmalloc dfree (rev (gs_log g)) [] (d_blocks d)
             (fun _ => bindD (modifyD (zexit g)) (fun _ => retD a)) d s Q ms HF).
    eapply ZcLift.implMD_bind_contP; [apply ZcLift.replayD_leaves| exact H|].
    intros u D' s' ms' _ H'.
    apply ZcLift.implMD_modify_l. apply ZcLift.implMD_modify_l. apply ZcLift.implMD_modify_r in H'.
    replace (zexit g (sd_blocks D' (d_blocks D' ++ d_blocks d)))
      with (sd_blocks (zexit g D') (d_blocks (zexit g D') ++ d_blocks d)) by (destruct D'; reflexivity).
    exact H'.
  Qed.
End ZliftSKitProofs.



Section ZliftSKit2.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation GH := (gzhooks zgS).

   
  Definition zexit_fields_stmt : Prop :=
    forall (g : zgS) (D : DS),
      zt_sys (d_t (zexit g D)) = gs_sys g /\ zt_errno (d_t (zexit g D)) = gs_errno g /\ d_alloc_n (zexit g D) = gs_tick g
      /\ d_blocks (zexit g D) = d_blocks D /\ d_sched32 (zexit g D) = d_sched32 D /\ d_cfg (zexit g D) = d_cfg D
      /\ d_h (zexit g D) = d_h D /\ d_arena (zexit g D) = d_arena D.
  Definition zt_eta2_stmt : Prop := forall t : zt, zt_set_errno (zt_set_sys t (zt_sys t)) (zt_errno t) = t.
  Definition zt_sys_same_errno_stmt : Prop :=
    forall (t : zt) e, zt_set_errno (zt_set_sys t (zt_sys t)) e = zt_set_errno t e.
  Definition sd_t_alloc_comm_stmt : Prop := forall (D : DS) t n, sd_alloc_n (sd_t D t) n = sd_t (sd_alloc_n D n) t.
  Definition sd_t_self_stmt : Prop := forall D : DS, sd_t D (d_t D) = D.

  

  Definition zliftS_of_zc_stmt : Prop :=
    forall (segs : list Segment) A garb (mz : forall G, ZIface.zhooks G -> SM G A) (d : DS) (a : A) (gz : zghost)
           (gs : zgS) (s : St) (Q : A * DS -> St -> machine_state -> Prop) (ms : machine_state),
      mz zghost (hooksD req_zc garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, gz) ->
      mz zgS (gh_z (hooksS garb)) (gs0 d) = Prog.MRet (a, gs) ->
      gs_log gs = zg_log gz -> gs_tick gs = zg_tick gz -> gs_sys gs = zt_sys (d_t d) ->
      gs_errno gs = (if has_deny (zg_log gz) then ENOMEM else zt_errno (d_t d)) ->
      implM segs (zliftZC dmalloc dfree req_zc garb (mz zghost) d) s Q ms ->
      implM segs (zliftS dmalloc dfree garb (fun hk => mz zgS (gh_z hk)) d) s Q ms.
End ZliftSKit2.

Section ZliftSKit2Proofs.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr zt zobj).

  Lemma zexit_fields : @zexit_fields_stmt ptr.
  Proof. intros g D. repeat split. Qed.
  Lemma zt_eta2 : zt_eta2_stmt.
  Proof. intros []; reflexivity. Qed.
  Lemma zt_sys_same_errno : zt_sys_same_errno_stmt.
  Proof. intros [] e; reflexivity. Qed.
  Lemma sd_t_alloc_comm : @sd_t_alloc_comm_stmt ptr.
  Proof. intros [] t n; reflexivity. Qed.
  Lemma sd_t_self : @sd_t_self_stmt ptr.
  Proof. intros []; reflexivity. Qed.

  Lemma zliftS_of_zc : @zliftS_of_zc_stmt St ptr dmalloc dfree.
  Proof.
    intros segs A garb mz d a gz gs s Q ms Ez Es HL HT HS HE H.
    apply (proj2 (zliftS_unfold dmalloc dfree segs A garb (fun hk => mz zgS (gh_z hk)) d a gs s Q ms Es)).
    unfold zliftZC in H. apply ZcLift.implMD_get_r in H. cbv beta in H. rewrite Ez in H.
    rewrite HL.
    eapply ZcLift.implMD_bind_contP; [apply (ZHooksSFacts.replayD_leaves_t dmalloc dfree)| exact H|].
    intros u D' s' ms' DT H'.
    unfold modify in H'. apply ZcLift.implMD_modify_r in H'.
    apply ZcLift.implMD_modify_l.
    replace (zexit gs D') with
      (if has_deny (zg_log gz) then sd_t (sd_alloc_n D' (zg_tick gz)) (zt_set_errno (d_t (sd_alloc_n D' (zg_tick gz))) ENOMEM)
       else sd_alloc_n D' (zg_tick gz)).
    - destruct (has_deny (zg_log gz)); cbv beta iota in H' |- *.
      + unfold modify in H'. apply ZcLift.implMD_modify_r in H'. exact H'.
      + exact H'.
    - unfold zexit. rewrite HS, HE, HT, <- DT. destruct (has_deny (zg_log gz)).
      + rewrite zt_sys_same_errno, sd_t_alloc_comm. reflexivity.
      + rewrite zt_eta2, sd_t_self. reflexivity.
  Qed.
End ZliftSKit2Proofs.
