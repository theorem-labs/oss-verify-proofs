(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzStateS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SysWfKeepD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Logic.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).

   
  Definition KHQ (Q : list (handle zobj) -> SysState.sysS -> Prop) {A} (m : MD A) : Prop :=
    dT (fun d : DS => Q (d_h d) (zt_sys (d_t d))) m (fun _ d => Q (d_h d) (zt_sys (d_t d))).

   
  Lemma KHQ_of_KHS : forall Q {A} (m : MD A), KHS m -> KHQ Q m.
  Proof.
    intros Q A m H. apply dT_at. intros d0 Q0.
    eapply dT_conseq; [exact (H (d_h d0) (zt_sys (d_t d0)))| intros d ->; split; reflexivity|].
    intros a d [E1 E2]. rewrite E1, E2. exact Q0.
  Qed.
   
  Lemma KHQ_of_KH : forall (Q : list (handle zobj) -> SysState.sysS -> Prop) {A} (m : MD A),
    (forall h S S', Q h S -> Q h S') -> KH m -> KHQ Q m.
  Proof.
    intros Q A m HS H. apply dT_at. intros d0 Q0.
    eapply dT_conseq; [exact (H (d_h d0))| intros d ->; reflexivity|].
    intros a d E. rewrite E. exact (HS _ _ _ Q0).
  Qed.
  Lemma KHQ_ret : forall Q {A} (a : A), KHQ Q (retD a).
  Proof. intros Q A a. apply dT_ret. auto. Qed.
  Lemma KHQ_bind : forall Q {A B} (m : MD A) (f : A -> MD B), KHQ Q m -> (forall a, KHQ Q (f a)) -> KHQ Q (bindD m f).
  Proof. intros Q A B m f Hm Hf. eapply dT_bind; [exact Hm| intros a; exact (Hf a)]. Qed.
  Lemma KHQ_get : forall Q, KHQ Q getD.
  Proof. intros Q. apply dT_get. auto. Qed.
  Lemma KHQ_unr : forall Q {A}, KHQ Q (unrD (A:=A)).
  Proof. intros Q A. apply dT_unr. Qed.
  Lemma KHQ_if : forall Q {A} (b : bool) (m1 m2 : MD A), KHQ Q m1 -> KHQ Q m2 -> KHQ Q (if b then m1 else m2).
  Proof. intros Q A [|] m1 m2 H1 H2; assumption. Qed.
   
  Lemma KHQ_at : forall Q {A} (m : MD A),
    (forall d0 : DS, Q (d_h d0) (zt_sys (d_t d0)) -> dT (fun d => d = d0) m (fun _ d => Q (d_h d) (zt_sys (d_t d)))) ->
    KHQ Q m.
  Proof. intros Q A m H. apply dT_at. exact H. Qed.
   
  Lemma KHQ_modify_set : forall Q i (e : DS -> handle zobj),
    (forall d : DS, Q (d_h d) (zt_sys (d_t d)) -> Q (set_nthN i (d_h d) (e d)) (zt_sys (d_t d))) ->
    KHQ Q (modifyD (fun d => sd_h d (set_nthN i (d_h d) (e d)))).
  Proof. intros Q i e He. apply dT_modify. intros d H. specialize (He d H). destruct d. exact He. Qed.

   
  Definition eag (h : list (handle zobj)) : Prop :=
    forall i g, h_p (nthN i h h_empty) = Some (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_READ -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzEA g.
  Definition KEA {A} (m : MD A) : Prop := KHQ (fun h _ => eag h) m.
   
  Definition keeps_ea {A} (P : DS -> Prop) (m : MD A) : Prop := dT P m (fun _ d => eag (d_h d)).

  Lemma keeps_ea_of_KEA : forall {A} (P : DS -> Prop) (m : MD A), (forall d, P d -> eag (d_h d)) -> KEA m -> keeps_ea P m.
  Proof. intros A P m HP H. eapply dT_conseq; [exact H| exact HP| auto]. Qed.

   
  Lemma eag_set : forall h i e, eag h ->
    (forall g, h_p e = Some (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_READ -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzEA g) -> eag (set_nthN i h e).
  Proof.
    intros h i e H He j g Hs M.
    destruct (nthN_set_nthN_cases h i j e h_empty) as [E|E]; rewrite E in Hs; [exact (He g Hs M)| exact (H j g Hs M)].
  Qed.
   
  Lemma eag_clear : forall h i, eag h -> eag (set_nthN i h h_empty).
  Proof. intros h i H. apply eag_set; [exact H| intros g Hg; discriminate Hg]. Qed.
  Lemma KEA_modify_set : forall i (e : DS -> handle zobj),
    (forall d g, h_p (e d) = Some (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_READ -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzEA g) ->
    KEA (modifyD (fun d => sd_h d (set_nthN i (d_h d) (e d)))).
  Proof. intros i e He. apply KHQ_modify_set. intros d H. apply eag_set; [exact H| apply He]. Qed.
End Logic.

 
Lemma slot_in_range_E (h : list (handle zobj)) i o : h_p (nthN i h h_empty) = Some o -> (N.to_nat i < length h)%nat.
Proof.
  intros Hp. destruct (Nat.lt_ge_cases (N.to_nat i) (length h)) as [Hi|Hi]; [exact Hi|].
  rewrite nthN_nth, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nth_oob h (N.to_nat i) h_empty Hi) in Hp. discriminate Hp.
Qed.

 
Lemma libinvD_DE : forall d : dstate bptr zt zobj,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.libinvD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_DE d <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.libinvD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D d /\ eag (d_h d).
Proof.
  intros d. split.
  - intros (P & O & S & B). split.
    + refine (conj P (conj _ (conj S B))). eapply Forall_impl; [| exact O].
      intros e H o Ho L. exact (proj1 (H o Ho L)).
    + intros i g Hp M. pose proof (slot_in_range_E (d_h d) i _ Hp) as Hi.
      assert (H1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_DE (ZO_gz g)).
      { rewrite nthN_nth in Hp.
        apply (proj1 (Forall_forall _ _) O (nth (N.to_nat i) (d_h d) h_empty)); [apply nth_In; exact Hi| exact Hp| reflexivity]. }
      exact (proj2 H1 M).
  - intros [(P & O & S & B) E]. refine (conj P (conj _ (conj S B))).
    apply Forall_forall. intros e Hin o Ho L. split; [exact (proj1 (Forall_forall _ _) O e Hin o Ho L)|].
    destruct o; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_EA]; try exact I.
    intros M. destruct (In_nth _ _ h_empty Hin) as (n & Hn & En).
    apply (E (N.of_nat n)); [rewrite nthN_nth, Nat2N.id, En; exact Ho| exact M].
Qed.

Section Sites.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation KILL := (z_killS (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) (zkillD_gz dmalloc dfree)).

   
  Lemma KEA_kill : forall kind p n, KEA (KILL kind p n).
  Proof. intros kind p n. apply KHQ_of_KH; [intros h S S' H; exact H| apply KH_kill]. Qed.

   
  Lemma KEA_hclear : forall slot, KEA (dsl_hclear (St:=St) KILL slot).
  Proof.
    intros slot. unfold dsl_hclear, DslPrimD.ret, DslPrimD.modify.
    apply KHQ_bind; [apply KHQ_of_KHS, KHS_handle_at| intros e].
    apply KHQ_if; [apply KHQ_ret|].
    apply KHQ_bind; [apply (KEA_modify_set slot (fun _ => h_empty)); cbn; intros _ g Hg; discriminate Hg| intros _].
    apply KEA_kill.
  Qed.

   
  Lemma KEA_hput : forall (L : dsl_limits) kind p n,
    (forall g, p = Some (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_READ -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzEA g) ->
    KEA (dsl_hput (St:=St) L KILL kind p n).
  Proof.
    intros L kind p n Hp. unfold dsl_hput, DslPrimD.ret, DslPrimD.modify.
    apply KHQ_bind; [apply KHQ_of_KHS, KHS_choice| intros slot].
    apply KHQ_bind; [apply KEA_hclear| intros _].
    apply KHQ_bind; [apply (KEA_modify_set slot (fun _ => {| h_kind := kind; h_p := p; h_n := n |})); cbn;
                     intros _ g Hg M; exact (Hp g Hg M)| intros _].
    apply KHQ_ret.
  Qed.

   
  Lemma KEA_hdrop : forall (L : dsl_limits) kind, KEA (dsl_hdrop (St:=St) L KILL kind).
  Proof.
    intros L kind. unfold dsl_hdrop, DslPrimD.ret.
    apply KHQ_bind; [apply KHQ_of_KHS, KHS_choice| intros start].
    apply KHQ_bind; [apply KHQ_get| intros d].
    destruct (hscan _ _ _ _ _ _); [| apply KHQ_ret].
    apply KHQ_bind; [apply KEA_hclear| intros _]. apply KHQ_ret.
  Qed.
End Sites.
