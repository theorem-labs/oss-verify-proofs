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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.         
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

 
Fixpoint ids_rm (b : N) (ids : list N) : list N :=
  match ids with [] => [] | b' :: r => if (b' =? b)%N then r else b' :: ids_rm b r end.
Fixpoint ids_replay (l : list zev) (ids : list N) : list N :=
  match l with
  | [] => ids
  | ZA b _ :: l' => ids_replay l' (b :: ids)
  | ZD _ :: l' => ids_replay l' ids
  | ZF b :: l' => ids_replay l' (ids_rm b ids)
  end.

Section ZliftSeqD.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation GH := (gzhooks zgS).

   
  Definition zliftS_seq_d_stmt : Prop :=
    forall (segs : list Segment) A B garb (m1 : GH -> SM zgS A) (m2 : A -> GH -> SM zgS B) (d : DS)
           (a1 : A) (t1 : Z) (s1 : SysState.sysS) (e1 : Z) (l1 : list zev)
           (a2 : B) (t2 : Z) (s2 : SysState.sysS) (e2 : Z) (l2 : list zev) (s : St)
           (Q1 : A * DS -> St -> machine_state -> Prop) (Q : B * DS -> St -> machine_state -> Prop) (ms : machine_state),
      m1 (hooksS garb) (gs0 d) = Prog.MRet (a1, mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l1) ->
      (forall l, m2 a1 (hooksS garb) (mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l)
                 = Prog.MRet (a2, mkGS t2 (d_sched32 d) (d_cfg d) s2 e2 (l2 ++ l))) ->
      implM segs (zliftS dmalloc dfree garb m1 d) s Q1 ms ->
      (forall d1 s1' ms1, Q1 (a1, d1) s1' ms1 ->
         d_alloc_n d1 = t1 -> d_sched32 d1 = d_sched32 d -> d_cfg d1 = d_cfg d ->
         d_t d1 = zt_set_errno (zt_set_sys (d_t d) s1) e1 ->
         map fst (d_blocks d1) = ids_replay (rev l1) (map fst (d_blocks d)) ->
         implM segs (zliftS dmalloc dfree garb (m2 a1) d1) s1' Q ms1) ->
      implM segs (zliftS dmalloc dfree garb (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) s Q ms.

   
  Lemma ids_rm_remove : forall b (T : list (N * (ptr * Z))), map fst (blk_remove b T) = ids_rm b (map fst T).
  Proof.
    intros b T. induction T as [|[b' pq] T IH]; cbn [blk_remove map fst ids_rm]; [reflexivity|].
    destruct (b' =? b)%N; cbn [map fst]; [reflexivity| rewrite IH; reflexivity].
  Qed.

  Lemma ids_rm_absent : forall b (T : list (N * (ptr * Z))), blk_lookup b T = None -> ids_rm b (map fst T) = map fst T.
  Proof.
    intros b T. induction T as [|[b' pq] T IH]; cbn [blk_lookup map fst ids_rm]; [reflexivity|].
    destruct (b' =? b)%N; [discriminate| intros H; rewrite (IH H); reflexivity].
  Qed.

   
  Lemma replayD_leaves_all : forall l (d : DS),
    ZcLift.mleaves (fun _ d' => ZcLift.dsame d d' /\ d_t d' = d_t d
                                /\ map fst (d_blocks d') = ids_replay l (map fst (d_blocks d)))
      (replayD dmalloc dfree l) d.
  Proof.
    induction l as [|e l IH]; intros d.
    - cbn [replayD ids_replay]. unfold ret. apply ZcLift.mleaves_retD.
      split; [split; [reflexivity| split; reflexivity]| split; reflexivity].
    - destruct e as [b req|tk|b]; cbn [replayD ids_replay].
      + eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros r d' ->.
        destruct r as [p|]; [| apply ZcLift.mleaves_unrD].
        unfold modify.
        eapply ZcLift.mleaves_bindD;
          [apply ZcLift.mleaves_modifyD with (P := fun _ d'' => d'' = sd_blocks d ((b, (p, req)) :: d_blocks d)); reflexivity|].
        intros _ d'' ->. eapply ZcLift.mleaves_mono; [apply IH|]. intros _ d3 ((E1 & E2 & E3) & E4 & E5).
        split; [split; [exact E1| split; [exact E2| exact E3]]| split; [exact E4| exact E5]].
      + apply IH.
      + eapply ZcLift.mleaves_bindD;
          [apply ZcLift.mleaves_getD with (P := fun d1 d2 => d1 = d /\ d2 = d); split; reflexivity|].
        intros d1 d2 [-> ->]. destruct (blk_lookup b (d_blocks d)) as [[p n]|] eqn:HLk.
        * eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros _ d' ->.
          unfold modify.
          eapply ZcLift.mleaves_bindD;
            [apply ZcLift.mleaves_modifyD with (P := fun _ d'' => d'' = sd_blocks d (blk_remove b (d_blocks d))); reflexivity|].
          intros _ d'' ->. eapply ZcLift.mleaves_mono; [apply IH|]. intros _ d3 ((E1 & E2 & E3) & E4 & E5).
          cbn [d_blocks sd_blocks] in E5. rewrite ids_rm_remove in E5.
          split; [split; [exact E1| split; [exact E2| exact E3]]| split; [exact E4| exact E5]].
        * rewrite (ids_rm_absent b _ HLk). apply IH.
  Qed.

  Lemma zliftS_seq_d : zliftS_seq_d_stmt.
  Proof.
    intros segs A B garb m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 s Q1 Q ms E1 E2 H1 HC.
    assert (E : (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) (hooksS garb) (gs0 d)
                = Prog.MRet (a2, mkGS t2 (d_sched32 d) (d_cfg d) s2 e2 (l2 ++ l1))).
    { cbv beta. unfold ZIface.sbind. rewrite E1. cbn [Prog.mbind fst snd]. exact (E2 l1). }
    apply (proj2 (ZliftSKitP.zliftS_unfold dmalloc dfree segs B garb _ d a2 _ s Q ms E)). cbn [gs_log].
    rewrite rev_app_distr.
    apply ZcLift.replayD_app.
    apply (proj1 (ZliftSKitP.zliftS_unfold dmalloc dfree segs A garb m1 d a1 _ s Q1 ms E1)) in H1. cbn [gs_log] in H1.
    eapply ZcLift.implMD_bind_contP; [apply replayD_leaves_all| exact H1|].
    intros u D' s' ms' ((S1 & S2 & S3) & S4 & S5) H'.
    apply ZcLift.implMD_modify_r in H'.
    set (g1 := mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l1) in *.
    assert (HE : evt segs (Q1 (a1, ZliftSKitP.zexit g1 D') s') ms') by exact H'.
    destruct (ZliftSKitP.zexit_fields g1 D') as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    eapply implM_evt; [exact HE|]. intros ms1 HQ.
    specialize (HC _ _ _ HQ).
    assert (T3 : d_t (ZliftSKitP.zexit g1 D') = zt_set_errno (zt_set_sys (d_t d) s1) e1).
    { unfold ZliftSKitP.zexit. cbn [d_t sd_alloc_n sd_t]. rewrite S4. reflexivity. }
    specialize (HC F3 ltac:(rewrite F5; exact S1) ltac:(rewrite F6; exact S2) T3 ltac:(rewrite F4; exact S5)).
    assert (E2' : m2 a1 (hooksS garb) (gs0 (ZliftSKitP.zexit g1 D'))
                  = Prog.MRet (a2, mkGS t2 (d_sched32 d) (d_cfg d) s2 e2 l2)).
    { pose proof (E2 []) as E20. rewrite app_nil_r in E20.
      change (gs0 (ZliftSKitP.zexit g1 D')) with (mkGS t1 (d_sched32 D') (d_cfg D') s1 e1 []).
      rewrite S1, S2. exact E20. }
    apply (proj1 (ZliftSKitP.zliftS_unfold dmalloc dfree segs B garb (m2 a1) _ _ _ s' Q ms1 E2')) in HC.
    apply (ZliftSKitP.replayD_zexit dmalloc dfree segs (rev l2) a2 g1
             (mkGS t2 (d_sched32 d) (d_cfg d) s2 e2 (l2 ++ l1)) D').
    exact HC.
  Qed.
End ZliftSeqD.
