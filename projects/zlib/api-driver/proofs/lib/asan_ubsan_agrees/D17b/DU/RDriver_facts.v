(*           for        (claim                     ;    )            (api r2          UBSAN, lps         ): D17b/DU/RDriver_facts.v,
   the r2 DU port: the 11-15 D17b/DU/RDriver_facts.v statements (package        , read through the replay filter; the same words
   as the DP twin over DUImg.psegs) with the plain-tactic proofs of                         (              ). Edits to the DP
   text: DPImg -> DUImg, D17b.DP RMalloc* -> D17b.DU RMalloc*, DP RunDraw -> DU RunDraw (as the 11-15 DU text). Same names
   (   ): tleaf, mleaf, impl_leaves, implM_leaves, bptr_eqb_refl', bptr_eqb_eq, lb_remove_notin, lb_remove_head,
   lb_remove_second. *)
(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]




 *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim STree Malloc MallocCtrl KInv Monad MI_Tree MI_Inv MI_Kit MI_Geom MI_WSlot MI_Sim MI_Contracts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocRep MallocBlocks MallocTree MallocHINV Malloc_iface MallocFacts_inv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* (port) [psegs] is DUImg.psegs (cjson had a local Notation rsegs here) *)

(* ================================================================== *)
(** ** §4 Leaves of a model run (to state facts about the ACTUAL result state of a call) *)

Section CANSEC1. Context {rc : runConstT}.
Fixpoint tleaf {R} (t : itree node R) (r : R) : Prop :=
  match t with
  | ITree.Ret r' => r' = r
  | ITree.Vis n k => exists rsp, tleaf (k rsp) r
  end.

Definition mleaf {A} (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PState A) (s : PState) (a : A) (s' : PState) : Prop := tleaf (c s) (Ok (a, s')).

Lemma impl_leaves : forall {R} (t : itree node R) (Q : R -> machine_state -> Prop) ms,
  impl psegs (at_node psegs) t Q ms -> impl psegs (at_node psegs) t (fun r ms' => Q r ms' /\ tleaf t r) ms.
Proof.
  induction t as [r|n k IH]; intros Q ms H; cbn in *.
  - eapply evt_mono; [exact H|]. intros ms' HQ. split; [exact HQ| reflexivity].
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp.
    eapply impl_mono; [apply IH; apply Hk|]. intros r ms' [HQ HL]. split; [exact HQ|]. exists rsp. exact HL.
Qed.

Lemma implM_leaves : forall {A} (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PState A) s (Q : A -> PState -> machine_state -> Prop) ms,
  implM psegs c s Q ms -> implM psegs c s (fun a s' ms' => Q a s' ms' /\ mleaf c s a s') ms.
Proof.
  intros A c s Q ms H. unfold implM, mleaf in *. eapply impl_mono; [apply impl_leaves; exact H|].
  intros [|[a s']] ms' [HQ HL]; cbn in *; [exact HQ|]. split; assumption.
Qed.


(** What the driver needs from the allocator model about block addresses: freeing a block keeps
    [ptr_addr] of the other live blocks (regions holding live blocks are never unmapped). *)
(* unused in this slice, removed at assembly: rfree_keeps_ptr_stmt *)
(* ================================================================== *)
(** ** §1 Leaves of embedded control trees *)

(* unused in this slice, removed at assembly: tleaf_bind *)

(* unused in this slice, removed at assembly: tleaf_ebind *)

(* unused in this slice, removed at assembly: mleaf_bind *)

(* unused in this slice, removed at assembly: mleaf_ret *)

(* unused in this slice, removed at assembly: mleaf_msys *)

(** one embedded allocator event never touches [ps_m]; peeks / undefined markers have no leaf *)
(* unused in this slice, removed at assembly: ev_step_leaf *)

(* unused in this slice, removed at assembly: membed_leaf *)

(* unused in this slice, removed at assembly: raw_free_leaf *)

(* ================================================================== *)
(** ** §2 free keeps the addresses of the other live blocks *)

(* unused in this slice, removed at assembly: conc_strip_eq *)

(* unused in this slice, removed at assembly: rfree_keeps_ptr_proof *)



(* ================================================================== *)
(** ** §3 Block-list bookkeeping (cjson Ref/RJson_kit §4, RJsonPrint_kit) *)

Lemma bptr_eqb_refl' : forall p, bptr_eqb p p = true.
Proof. intros [[r o] z]. unfold bptr_eqb, aptr_eqb. cbn. rewrite N.eqb_refl, !Z.eqb_refl. reflexivity. Qed.

Lemma bptr_eqb_eq : forall p q, bptr_eqb p q = true -> p = q.
Proof.
  intros [[r o] z] [[r' o'] z'] H. unfold bptr_eqb, aptr_eqb in H. cbn in H.
  apply andb_true_iff in H. destruct H as [H1 H2]. apply andb_true_iff in H1. destruct H1 as [H0 H1].
  apply N.eqb_eq in H0. apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. subst. reflexivity.
Qed.

Lemma lb_remove_notin : forall p LB, ~ In p (map blk_id LB) -> lb_remove p LB = LB.
Proof.
  intros p LB. unfold lb_remove. induction LB as [|b LB IH]; intros H; [reflexivity|].
  rewrite filter_cons. cbn [map In] in H. destruct (decide _) as [Y|N].
  - rewrite IH; [reflexivity|]. intros H'. apply H. right. exact H'.
  - exfalso. destruct (bptr_eqb (blk_id b) p) eqn:E.
    + apply H. left. apply bptr_eqb_eq in E. exact E.
    + apply N. cbn [negb]. exact I.
Qed.

(** freeing the head block of a NoDup list *)
Lemma lb_remove_head : forall b LB, List.NoDup (map blk_id (b :: LB)) -> lb_remove (blk_id b) (b :: LB) = LB.
Proof.
  intros b LB ND. cbn [map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _].
  unfold lb_remove. rewrite filter_cons, bptr_eqb_refl'. destruct (decide _) as [Y|N]; [exfalso; exact Y|].
  apply (lb_remove_notin (blk_id b) LB). exact NI.
Qed.

(* unused in this slice, removed at assembly: lb_remove_hd *)

(** freeing the second block *)
Lemma lb_remove_second : forall p b0 b LB,
  blk_id b = p -> List.NoDup (map blk_id (b0 :: b :: LB)) -> lb_remove p (b0 :: b :: LB) = b0 :: LB.
Proof.
  intros p b0 b LB <- ND. unfold lb_remove. rewrite filter_cons.
  cbn [map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI ND].
  destruct (decide _) as [Y|N].
  - f_equal. apply (lb_remove_head b LB). exact ND.
  - exfalso. apply N. destruct (bptr_eqb (blk_id b0) (blk_id b)) eqn:E; [| exact I].
    apply bptr_eqb_eq in E. apply NI. left. symmetry. exact E.
Qed.
End CANSEC1.
