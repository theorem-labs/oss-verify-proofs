(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState Malloc.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.   

Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

 
Definition errc_log (l : list zev) (e : Z) : Z := if has_deny l then ENOMEM else e.

Definition has_deny_nil_stmt : Prop := has_deny [] = false.
Definition has_deny_ZD_stmt : Prop := forall i l, has_deny (ZD i :: l) = true.
Definition has_deny_ZA_stmt : Prop := forall b r l, has_deny (ZA b r :: l) = has_deny l.
Definition has_deny_ZF_stmt : Prop := forall b l, has_deny (ZF b :: l) = has_deny l.
Definition has_deny_app_stmt : Prop := forall l1 l2, has_deny (l1 ++ l2) = has_deny l1 || has_deny l2.
Definition has_deny_rev_stmt : Prop := forall l, has_deny (rev l) = has_deny l.

Definition errc_log_nil_stmt : Prop := forall e, errc_log [] e = e.
Definition errc_log_ZD_stmt : Prop := forall i l e, errc_log (ZD i :: l) e = ENOMEM.
Definition errc_log_ZA_stmt : Prop := forall b r l e, errc_log (ZA b r :: l) e = errc_log l e.
Definition errc_log_ZF_stmt : Prop := forall b l e, errc_log (ZF b :: l) e = errc_log l e.

 
Lemma has_deny_nil : has_deny_nil_stmt.
Proof. reflexivity. Qed.
Lemma has_deny_ZD : has_deny_ZD_stmt.
Proof. intros i l. reflexivity. Qed.
Lemma has_deny_ZA : has_deny_ZA_stmt.
Proof. intros b r l. reflexivity. Qed.
Lemma has_deny_ZF : has_deny_ZF_stmt.
Proof. intros b l. reflexivity. Qed.
Lemma has_deny_app : has_deny_app_stmt.
Proof.
  intros l1 l2. induction l1 as [|e l1 IH]; [reflexivity|].
  destruct e as [b r|i|b]; cbn [has_deny app]; [exact IH| reflexivity| exact IH].
Qed.
Lemma has_deny_rev : has_deny_rev_stmt.
Proof.
  intros l. induction l as [|e l IH]; [reflexivity|].
  cbn [rev]. rewrite (has_deny_app (rev l) [e]), IH.
  destruct e as [b r|i|b]; cbn [has_deny]; [apply orb_false_r| apply orb_true_r| apply orb_false_r].
Qed.
Lemma errc_log_nil : errc_log_nil_stmt.
Proof. intros e. reflexivity. Qed.
Lemma errc_log_ZD : errc_log_ZD_stmt.
Proof. intros i l e. reflexivity. Qed.
Lemma errc_log_ZA : errc_log_ZA_stmt.
Proof. intros b r l e. reflexivity. Qed.
Lemma errc_log_ZF : errc_log_ZF_stmt.
Proof. intros b l e. reflexivity. Qed.

Section ZliftZC.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr zt zobj).

   
  Definition zlog {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (d : DS) : list zev :=
    match m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) with
    | Prog.MRet (_, g) => zg_log g
    | _ => []
    end.

   
  Definition zc_errno_fix (l : list zev) (d1 : DS) : DS :=
    if has_deny l then sd_t d1 (zt_set_errno (d_t d1) ENOMEM) else d1.

  Definition zc_errno_fix_errno_stmt : Prop :=
    forall l (d1 : DS), zt_errno (d_t (zc_errno_fix l d1)) = errc_log l (zt_errno (d_t d1)).
  Definition zc_errno_fix_t_stmt : Prop :=
    forall l (d1 : DS), d_t (zc_errno_fix l d1) = zt_set_errno (d_t d1) (errc_log l (zt_errno (d_t d1))).
   
  Definition zc_errno_fix_rest_stmt : Prop :=
    forall l (d1 : DS), d_alloc_n (zc_errno_fix l d1) = d_alloc_n d1 /\ d_blocks (zc_errno_fix l d1) = d_blocks d1
                        /\ d_sched32 (zc_errno_fix l d1) = d_sched32 d1 /\ d_cfg (zc_errno_fix l d1) = d_cfg d1
                        /\ d_h (zc_errno_fix l d1) = d_h d1 /\ d_arena (zc_errno_fix l d1) = d_arena d1.

   
  Definition zliftZC_implM_of_stmt : Prop :=
    forall (segs : list Segment) A (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (d : DS) (st : St)
           (Q : A * DS -> St -> machine_state -> Prop) (ms : machine_state),
      implM segs (zliftD dmalloc dfree req garb m d) st
        (fun r st' ms' => Q (fst r, zc_errno_fix (zlog req garb m d) (snd r)) st' ms') ms ->
      implM segs (zliftZC dmalloc dfree req garb m d) st Q ms.
  Definition zliftZC_implM_to_stmt : Prop :=
    forall (segs : list Segment) A (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (d : DS) (st : St)
           (Q : A * DS -> St -> machine_state -> Prop) (ms : machine_state),
      implM segs (zliftZC dmalloc dfree req garb m d) st Q ms ->
      implM segs (zliftD dmalloc dfree req garb m d) st
        (fun r st' ms' => Q (fst r, zc_errno_fix (zlog req garb m d) (snd r)) st' ms') ms.

   
  Definition zc_errno_fix_nodeny_stmt : Prop :=
    forall l (d1 : DS), has_deny l = false -> zc_errno_fix l d1 = d1.
  Definition zliftZC_implM_nodeny_stmt : Prop :=
    forall (segs : list Segment) A (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (d : DS) (st : St)
           (Q : A * DS -> St -> machine_state -> Prop) (ms : machine_state),
      has_deny (zlog req garb m d) = false ->
      (implM segs (zliftZC dmalloc dfree req garb m d) st Q ms <-> implM segs (zliftD dmalloc dfree req garb m d) st Q ms).

  

  Definition zt_set_errno_same_stmt : Prop := forall t : zt, zt_set_errno t (zt_errno t) = t.
  Definition zt_errno_set_stmt : Prop := forall (t : zt) (e : Z), zt_errno (zt_set_errno t e) = e.
  Definition replayD_leaves_t_stmt : Prop :=
    forall (l : list zev) (d : DS), ZcLift.mleaves (fun _ d' => d_t d' = d_t d) (replayD dmalloc dfree l) d.

  Definition zliftZC_unfold_stmt : Prop :=
    forall (segs : list Segment) (A : Type) (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (d : DS) (a : A)
           (g : zghost) (s : St) (Q : A * DS -> St -> machine_state -> Prop) (ms : machine_state),
      m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
      (implM segs (zliftZC dmalloc dfree req garb m d) s Q ms <->
       implM segs (bindD (replayD dmalloc dfree (rev (zg_log g)))
                     (fun _ => bindD (modifyD (fun d0 => sd_alloc_n d0 (zg_tick g)))
                       (fun _ => bindD (if has_deny (zg_log g) then modifyD (fun d0 => sd_t d0 (zt_set_errno (d_t d0) ENOMEM))
                                        else retD tt)
                         (fun _ => retD a))) d) s Q ms).

   
  Definition zliftZC_seq_stmt : Prop :=
    forall (segs : list Segment) (A B : Type) (req garb : Z -> Z -> Z) (m1 : zhooks zghost -> SM zghost A)
           (m2 : A -> zhooks zghost -> SM zghost B) (m : zhooks zghost -> SM zghost B)
           (d : DS) (a1 : A) (g1 : zghost) (a2 : B) (t2 : Z) (l2 : list zev) (s : St)
           (Q1 : A * DS -> St -> machine_state -> Prop) (Q : B * DS -> St -> machine_state -> Prop) (ms : machine_state),
      m1 (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a1, g1) ->
      m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a2, mkG t2 (d_sched32 d) (d_cfg d) (l2 ++ zg_log g1)) ->
      m2 a1 (hooksD req garb) (mkG (zg_tick g1) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a2, mkG t2 (d_sched32 d) (d_cfg d) l2) ->
      implM segs (zliftZC dmalloc dfree req garb m1 d) s Q1 ms ->
      (forall d1 s1 ms1, Q1 (a1, d1) s1 ms1 -> implM segs (zliftZC dmalloc dfree req garb (m2 a1) d1) s1 Q ms1) ->
      implM segs (zliftZC dmalloc dfree req garb m d) s Q ms.

   
  Definition zliftZC_tbl_stmt : Prop :=
    forall (segs : list Segment) (A : Type) (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (d : DS) (a : A)
           (g : zghost) (s : St) (Q : A * DS -> St -> machine_state -> Prop) (ms : machine_state),
      m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
      ZcLift.frees_ok (rev (zg_log g)) [] ->
      implM segs (zliftZC dmalloc dfree req garb m (sd_blocks d [])) s
        (fun r s' ms' => Q (fst r, sd_blocks (snd r) (d_blocks (snd r) ++ d_blocks d)) s' ms') ms ->
      implM segs (zliftZC dmalloc dfree req garb m d) s Q ms.

   
  Lemma zt_set_errno_same : zt_set_errno_same_stmt.
  Proof. intros t. destruct t; reflexivity. Qed.
  Lemma zt_errno_set : zt_errno_set_stmt.
  Proof. intros t e. reflexivity. Qed.

  Lemma zc_errno_fix_errno : zc_errno_fix_errno_stmt.
  Proof. intros l d1. unfold zc_errno_fix, errc_log. destruct (has_deny l); reflexivity. Qed.
  Lemma zc_errno_fix_t : zc_errno_fix_t_stmt.
  Proof.
    intros l d1. unfold zc_errno_fix, errc_log. destruct (has_deny l); [reflexivity|].
    symmetry. apply zt_set_errno_same.
  Qed.
  Lemma zc_errno_fix_rest : zc_errno_fix_rest_stmt.
  Proof. intros l d1. unfold zc_errno_fix. destruct (has_deny l); repeat split. Qed.
  Lemma zc_errno_fix_nodeny : zc_errno_fix_nodeny_stmt.
  Proof. intros l d1 H. unfold zc_errno_fix. rewrite H. reflexivity. Qed.

   
  Lemma replayD_leaves_dt : forall (l : list zev) (d : DS),
    ZcLift.mleaves (fun _ d' => ZcLift.dsame d d' /\ d_t d' = d_t d) (replayD dmalloc dfree l) d.
  Proof.
    induction l as [|e l IH]; intros d.
    - cbn [replayD]. unfold ret. apply ZcLift.mleaves_retD. split; [split; [reflexivity| split; reflexivity]| reflexivity].
    - destruct e as [b req|tk|b]; cbn [replayD].
      + eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros r d' ->.
        destruct r as [p|]; [| apply ZcLift.mleaves_unrD].
        unfold modify.
        eapply ZcLift.mleaves_bindD;
          [apply ZcLift.mleaves_modifyD with (P := fun _ d'' => d'' = sd_blocks d ((b, (p, req)) :: d_blocks d)); reflexivity|].
        intros _ d'' ->. eapply ZcLift.mleaves_mono; [apply IH|]. intros _ d3 ((E1 & E2 & E3) & E4).
        split; [split; [exact E1| split; [exact E2| exact E3]]| rewrite E4; destruct d; reflexivity].
      + apply IH.
      + eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_getD with (P := fun d1 d2 => d1 = d /\ d2 = d); split; reflexivity|].
        intros d1 d2 [-> ->]. destruct (blk_lookup b (d_blocks d)) as [[p n]|].
        * eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros _ d' ->.
          unfold modify.
          eapply ZcLift.mleaves_bindD;
            [apply ZcLift.mleaves_modifyD with (P := fun _ d'' => d'' = sd_blocks d (blk_remove b (d_blocks d))); reflexivity|].
          intros _ d'' ->. eapply ZcLift.mleaves_mono; [apply IH|]. intros _ d3 ((E1 & E2 & E3) & E4).
          split; [split; [exact E1| split; [exact E2| exact E3]]| rewrite E4; destruct d; reflexivity].
        * apply IH.
  Qed.
  Lemma replayD_leaves_t : replayD_leaves_t_stmt.
  Proof.
    intros l d. eapply ZcLift.mleaves_mono; [apply replayD_leaves_dt|]. intros _ d' [_ E]. exact E.
  Qed.

  Lemma zliftZC_unfold : zliftZC_unfold_stmt.
  Proof.
    intros segs A req garb m d a g s Q ms E. unfold zliftZC. split; intros H0.
    - apply ZcLift.implMD_get_r in H0. cbv beta in H0. rewrite E in H0. exact H0.
    - apply ZcLift.implMD_get_l. cbv beta. rewrite E. exact H0.
  Qed.

  Lemma zliftZC_implM_of : zliftZC_implM_of_stmt.
  Proof.
    intros segs A req garb m d st Q ms H. unfold zlog in H.
    destruct (m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])) as [[a g]|bs k|c|k] eqn:E;
      cbv beta iota in H.
    - apply (proj2 (zliftZC_unfold segs A req garb m d a g st Q ms E)).
      apply (proj1 (ZcLift.zliftD_unfold segs dmalloc dfree req garb m d a g st _ ms E)) in H.
      eapply ZcLift.implMD_bind_contP; [apply ZcLift.replayD_leaves| exact H|].
      intros u D' s' ms' _ H'. cbv beta in H' |- *.
      apply ZcLift.implMD_modify_r in H'. apply ZcLift.implMD_modify_l. cbv beta in H' |- *.
      unfold zc_errno_fix in H'.
      destruct (has_deny (zg_log g)); [apply ZcLift.implMD_modify_l|]; exact H'.
    - unfold zliftZC. apply ZcLift.implMD_get_l. cbv beta. rewrite E. exact (implM_unr segs st Q ms).
    - unfold zliftZC. apply ZcLift.implMD_get_l. cbv beta. rewrite E. exact (implM_unr segs st Q ms).
    - unfold zliftZC. apply ZcLift.implMD_get_l. cbv beta. rewrite E. exact (implM_unr segs st Q ms).
  Qed.

  Lemma zliftZC_implM_to : zliftZC_implM_to_stmt.
  Proof.
    intros segs A req garb m d st Q ms H. unfold zlog.
    destruct (m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])) as [[a g]|bs k|c|k] eqn:E; cbv beta iota.
    - apply (proj1 (zliftZC_unfold segs A req garb m d a g st Q ms E)) in H.
      apply (proj2 (ZcLift.zliftD_unfold segs dmalloc dfree req garb m d a g st _ ms E)).
      eapply ZcLift.implMD_bind_contP; [apply ZcLift.replayD_leaves| exact H|].
      intros u D' s' ms' _ H'. cbv beta in H' |- *.
      apply ZcLift.implMD_modify_r in H'. apply ZcLift.implMD_modify_l. cbv beta in H' |- *.
      unfold zc_errno_fix.
      destruct (has_deny (zg_log g)); [apply ZcLift.implMD_modify_r in H'|]; exact H'.
    - unfold zliftD. apply ZcLift.implMD_get_l. cbv beta. rewrite E. exact (implM_unr segs st _ ms).
    - unfold zliftD. apply ZcLift.implMD_get_l. cbv beta. rewrite E. exact (implM_unr segs st _ ms).
    - unfold zliftD. apply ZcLift.implMD_get_l. cbv beta. rewrite E. exact (implM_unr segs st _ ms).
  Qed.

  Lemma zliftZC_implM_nodeny : zliftZC_implM_nodeny_stmt.
  Proof.
    intros segs A req garb m d st Q ms HN. split; intros H.
    - pose proof (zliftZC_implM_to segs A req garb m d st Q ms H) as H1.
      eapply implM_mono; [exact H1|]. intros [a D] s' ms' HQ. cbv beta in HQ. cbn [fst snd] in HQ.
      rewrite (zc_errno_fix_nodeny _ D HN) in HQ. exact HQ.
    - apply (zliftZC_implM_of segs A req garb m d st Q ms).
      eapply implM_mono; [exact H|]. intros [a D] s' ms' HQ. cbv beta. cbn [fst snd].
      rewrite (zc_errno_fix_nodeny _ D HN). exact HQ.
  Qed.

  Lemma zliftZC_tbl : zliftZC_tbl_stmt.
  Proof.
    intros segs A req garb m d a g s Q ms E HF H.
    assert (E0 : m (hooksD req garb) (mkG (d_alloc_n (sd_blocks d [])) (d_sched32 (sd_blocks d [])) (d_cfg (sd_blocks d [])) [])
                 = Prog.MRet (a, g)) by (destruct d; exact E).
    apply (proj1 (zliftZC_unfold segs A req garb m (sd_blocks d []) a g s _ ms E0)) in H.
    apply (proj2 (zliftZC_unfold segs A req garb m d a g s Q ms E)).
    rewrite <- (ZcLift.sd_blocks_self d) at 1.
    apply (ZcLift.replayD_tbl segs dmalloc dfree (rev (zg_log g)) [] (d_blocks d)
             (fun _ => bindD (modifyD (fun d0 => sd_alloc_n d0 (zg_tick g)))
                         (fun _ => bindD (if has_deny (zg_log g) then modifyD (fun d0 => sd_t d0 (zt_set_errno (d_t d0) ENOMEM))
                                          else retD tt)
                                     (fun _ => retD a)))
             d s Q ms HF).
    eapply ZcLift.implMD_bind_contP; [apply ZcLift.replayD_leaves| exact H|].
    intros u D' s' ms' _ H'. cbv beta in H' |- *.
    apply ZcLift.implMD_modify_l. cbv beta. apply ZcLift.implMD_modify_l. cbv beta.
    apply ZcLift.implMD_modify_r in H'. cbv beta in H'.
    destruct (has_deny (zg_log g)).
    - apply ZcLift.implMD_modify_l. cbv beta. apply ZcLift.implMD_modify_r in H'. cbv beta in H'.
      assert (EQ : forall D0 : DS,
                 sd_t (sd_alloc_n (sd_blocks D0 (d_blocks D0 ++ d_blocks d)) (zg_tick g))
                   (zt_set_errno (d_t (sd_alloc_n (sd_blocks D0 (d_blocks D0 ++ d_blocks d)) (zg_tick g))) ENOMEM)
                 = sd_blocks (sd_t (sd_alloc_n D0 (zg_tick g)) (zt_set_errno (d_t (sd_alloc_n D0 (zg_tick g))) ENOMEM))
                     (d_blocks (sd_t (sd_alloc_n D0 (zg_tick g)) (zt_set_errno (d_t (sd_alloc_n D0 (zg_tick g))) ENOMEM))
                      ++ d_blocks d))
        by (intros D0; destruct D0; reflexivity).
      rewrite EQ. exact H'.
    - assert (EQ : forall D0 : DS,
                 sd_alloc_n (sd_blocks D0 (d_blocks D0 ++ d_blocks d)) (zg_tick g)
                 = sd_blocks (sd_alloc_n D0 (zg_tick g)) (d_blocks (sd_alloc_n D0 (zg_tick g)) ++ d_blocks d))
        by (intros D0; destruct D0; reflexivity).
      rewrite EQ. exact H'.
  Qed.

   
  Lemma sd_alloc_n_t_alloc_n : forall (D : DS) t1 t2 x, sd_alloc_n (sd_t (sd_alloc_n D t1) x) t2 = sd_t (sd_alloc_n D t2) x.
  Proof. intros D t1 t2 x. destruct D; reflexivity. Qed.
  Lemma d_t_sd_alloc_n : forall (D : DS) t, d_t (sd_alloc_n D t) = d_t D.
  Proof. intros D t. reflexivity. Qed.
  Lemma d_t_sd_t : forall (D : DS) x, d_t (sd_t D x) = x.
  Proof. intros D x. reflexivity. Qed.
  Lemma sd_t_twice : forall (D : DS) x y, sd_t (sd_t D x) y = sd_t D y.
  Proof. intros D x y. destruct D; reflexivity. Qed.
  Lemma sd_alloc_n_twice : forall (D : DS) t1 t2, sd_alloc_n (sd_alloc_n D t1) t2 = sd_alloc_n D t2.
  Proof. intros D t1 t2. destruct D; reflexivity. Qed.
  Lemma zt_set_errno_twice : forall (t : zt) a b, zt_set_errno (zt_set_errno t a) b = zt_set_errno t b.
  Proof. intros t a b. destruct t; reflexivity. Qed.

   
  Lemma replayD_from_G : forall (segs : list Segment) (G : DS -> DS),
    (forall D x, G (sd_blocks D x) = sd_blocks (G D) x) -> (forall D, d_blocks (G D) = d_blocks D) ->
    forall (l : list zev) {B} (k : unit -> MD St ptr zt zobj B) (d : DS) s Q ms,
      implM segs (bindD (replayD dmalloc dfree l) k (G d)) s Q ms ->
      implM segs (bindD (replayD dmalloc dfree l) (fun u => bindD (modifyD G) (fun _ => k u)) d) s Q ms.
  Proof.
    intros segs G HG HB l. induction l as [|e l IH]; intros B k d s Q ms H0.
    - change (implM segs (k tt (G d)) s Q ms) in H0.
      change (implM segs (bindD (modifyD G) (fun _ => k tt) d) s Q ms).
      apply ZcLift.implMD_modify_l. exact H0.
    - destruct e as [b req|tk|b]; cbn [replayD] in H0 |- *.
      + apply ZcLift.implMD_assoc_l. apply ZcLift.implMD_assoc_r in H0.
        eapply ZcLift.implMD_liftP_d; [exact H0|]. intros r s' ms' H'. cbv beta in H' |- *.
        destruct r as [p|]; cbv beta iota in H' |- *; [| apply ZcLift.implMD_unr_bind].
        unfold modify in H' |- *.
        apply ZcLift.implMD_assoc_r in H'. apply ZcLift.implMD_modify_r in H'. cbv beta in H'.
        apply ZcLift.implMD_assoc_l. apply ZcLift.implMD_modify_l. cbv beta.
        rewrite HB in H'. rewrite <- HG in H'. apply IH. exact H'.
      + apply IH. exact H0.
      + apply ZcLift.implMD_assoc_l. apply ZcLift.implMD_get_l. apply ZcLift.implMD_assoc_r in H0.
        apply ZcLift.implMD_get_r in H0. cbv beta in H0 |- *. rewrite HB in H0.
        destruct (blk_lookup b (d_blocks d)) as [[p n]|]; cbv beta iota in H0 |- *.
        * apply ZcLift.implMD_assoc_l. apply ZcLift.implMD_assoc_r in H0.
          eapply ZcLift.implMD_liftP_d; [exact H0|]. intros u s' ms' H'. cbv beta in H' |- *. unfold modify in H' |- *.
          apply ZcLift.implMD_assoc_r in H'. apply ZcLift.implMD_modify_r in H'. cbv beta in H'.
          apply ZcLift.implMD_assoc_l. apply ZcLift.implMD_modify_l. cbv beta.
          rewrite HB in H'. rewrite <- HG in H'. apply IH. exact H'.
        * apply IH. exact H0.
  Qed.

  Lemma zliftZC_seq : zliftZC_seq_stmt.
  Proof.
    intros segs A B req garb m1 m2 m d a1 g1 a2 t2 l2 s Q1 Q ms E1 E E2 H1 HC.
    apply (proj2 (zliftZC_unfold segs B req garb m d _ _ s Q ms E)). cbn [zg_log zg_tick].
    rewrite rev_app_distr. apply (ZcLift.replayD_app segs dmalloc dfree).
    apply (proj1 (zliftZC_unfold segs A req garb m1 d _ _ s Q1 ms E1)) in H1.
    eapply ZcLift.implMD_bind_contP; [apply replayD_leaves_dt| exact H1|].
    intros u D' s' ms' ((S1 & S2 & S3) & ST) H'. cbv beta in H' |- *.
    apply ZcLift.implMD_modify_r in H'. cbv beta in H'.
    rewrite (has_deny_app l2 (zg_log g1)).
    destruct (has_deny (zg_log g1)) eqn:HD1.
    -  
      cbv iota in H'. apply ZcLift.implMD_modify_r in H'. cbv beta in H'.
      pose (G := fun D0 : DS => sd_t (sd_alloc_n D0 (zg_tick g1)) (zt_set_errno (d_t (sd_alloc_n D0 (zg_tick g1))) ENOMEM)).
      assert (HE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Exec.evt segs (Q1 (a1, G D') s') ms') by exact H'.
      eapply implM_evt; [exact HE|]. intros ms1 HQ.
      specialize (HC _ _ _ HQ).
      assert (E2' : m2 a1 (hooksD req garb) (mkG (d_alloc_n (G D')) (d_sched32 (G D')) (d_cfg (G D')) [])
                    = Prog.MRet (a2, mkG t2 (d_sched32 d) (d_cfg d) l2)).
      { unfold G. cbn [d_alloc_n d_sched32 d_cfg sd_alloc_n sd_t]. rewrite S1, S2. exact E2. }
      apply (proj1 (zliftZC_unfold segs B req garb (m2 a1) (G D') a2 _ s' Q ms1 E2')) in HC. cbn [zg_log zg_tick] in HC.
      assert (HG : forall D0 x, G (sd_blocks D0 x) = sd_blocks (G D0) x) by (intros D0 x; unfold G; destruct D0; reflexivity).
      assert (HB : forall D0, d_blocks (G D0) = d_blocks D0) by (intros D0; unfold G; destruct D0; reflexivity).
      apply (replayD_from_G segs G HG HB) in HC.
      eapply ZcLift.implMD_bind_contP; [apply ZcLift.replayD_leaves| exact HC|].
      intros u2 D2 s2 ms2 _ H2. cbv beta in H2 |- *.
      apply ZcLift.implMD_modify_r in H2. cbv beta in H2. apply ZcLift.implMD_modify_r in H2. cbv beta in H2.
      apply ZcLift.implMD_modify_l. cbv beta. unfold G in H2. cbv beta in H2.
      destruct (has_deny l2); cbn [orb] in H2 |- *.
      + apply ZcLift.implMD_modify_l. cbv beta. apply ZcLift.implMD_modify_r in H2. cbv beta in H2.
        rewrite ?sd_alloc_n_t_alloc_n, ?d_t_sd_t, ?sd_t_twice, ?d_t_sd_alloc_n, ?zt_set_errno_twice in H2.
        rewrite ?d_t_sd_alloc_n. exact H2.
      + apply ZcLift.implMD_modify_l. cbv beta.
        rewrite ?sd_alloc_n_t_alloc_n, ?d_t_sd_alloc_n in H2. rewrite ?d_t_sd_alloc_n. exact H2.
    -  
      pose (G := fun D0 : DS => sd_alloc_n D0 (zg_tick g1)).
      assert (HE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Exec.evt segs (Q1 (a1, G D') s') ms') by exact H'.
      eapply implM_evt; [exact HE|]. intros ms1 HQ.
      specialize (HC _ _ _ HQ).
      assert (E2' : m2 a1 (hooksD req garb) (mkG (d_alloc_n (G D')) (d_sched32 (G D')) (d_cfg (G D')) [])
                    = Prog.MRet (a2, mkG t2 (d_sched32 d) (d_cfg d) l2)).
      { unfold G. cbn [d_alloc_n d_sched32 d_cfg sd_alloc_n]. rewrite S1, S2. exact E2. }
      apply (proj1 (zliftZC_unfold segs B req garb (m2 a1) (G D') a2 _ s' Q ms1 E2')) in HC. cbn [zg_log zg_tick] in HC.
      assert (HG : forall D0 x, G (sd_blocks D0 x) = sd_blocks (G D0) x) by (intros D0 x; unfold G; destruct D0; reflexivity).
      assert (HB : forall D0, d_blocks (G D0) = d_blocks D0) by (intros D0; unfold G; destruct D0; reflexivity).
      apply (replayD_from_G segs G HG HB) in HC.
      eapply ZcLift.implMD_bind_contP; [apply ZcLift.replayD_leaves| exact HC|].
      intros u2 D2 s2 ms2 _ H2. cbv beta in H2 |- *.
      apply ZcLift.implMD_modify_r in H2. cbv beta in H2. apply ZcLift.implMD_modify_r in H2. cbv beta in H2.
      apply ZcLift.implMD_modify_l. cbv beta. unfold G in H2. cbv beta in H2.
      destruct (has_deny l2); cbn [orb] in H2 |- *.
      + apply ZcLift.implMD_modify_l. cbv beta. apply ZcLift.implMD_modify_r in H2. cbv beta in H2.
        rewrite ?sd_alloc_n_twice, ?d_t_sd_alloc_n in H2. rewrite ?d_t_sd_alloc_n. exact H2.
      + rewrite ?sd_alloc_n_twice in H2. exact H2.
  Qed.
End ZliftZC.
