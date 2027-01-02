(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzCloseRunS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export BudKeepD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Logic.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).

   
  Definition okg (d : DS) : Prop :=
    forall i g, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g.

   
  Definition KHSa {A} (h : list (handle zobj)) (S : SysState.sysS) (m : MD A) : Prop :=
    dT (fun d : DS => d_h d = h /\ zt_sys (d_t d) = S) m (fun _ d => d_h d = h /\ zt_sys (d_t d) = S).
  Definition KHS {A} (m : MD A) : Prop := forall h S, KHSa h S m.

   
  Variable I : SysState.sysS -> Prop.

   
  Definition KW {A} (m : MD A) : Prop :=
    dT (fun d : DS => I (zt_sys (d_t d)) /\ okg d) m (fun _ d => I (zt_sys (d_t d)) /\ okg d).

  Lemma okg_eqh : forall (d d' : DS), d_h d' = d_h d -> okg d -> okg d'.
  Proof. intros d d' E H i g Hs. rewrite E in Hs. exact (H i g Hs). Qed.

   
  Lemma okg_set : forall (d : DS) i e, okg d -> (forall g, h_p e = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g) ->
    okg (sd_h d (set_nthN i (d_h d) e)).
  Proof.
    intros d i e H He j g Hs. destruct d. cbn in Hs.
    destruct (nthN_set_nthN_cases d_h i j e h_empty) as [E|E]; rewrite E in Hs; [exact (He g Hs)| exact (H j g Hs)].
  Qed.

   
  Lemma KW_of_KHS : forall {A} (m : MD A), KHS m -> KW m.
  Proof.
    intros A m H. apply dT_at. intros d0 [W0 O0].
    eapply dT_conseq; [exact (H (d_h d0) (zt_sys (d_t d0)))| intros d ->; split; reflexivity|].
    intros a d [E1 E2]. split; [rewrite E2; exact W0| exact (okg_eqh d0 d E1 O0)].
  Qed.
  Lemma KHSa_of : forall {A} (m : MD A) h S, KHS m -> KHSa h S m.
  Proof. intros A m h S H. exact (H h S). Qed.
  Lemma KHSa_ret : forall {A} (a : A) h S, KHSa h S (retD a).
  Proof. intros A a h S. apply dT_ret. auto. Qed.
  Lemma KHSa_bind : forall {A B} (m : MD A) (f : A -> MD B) h S, KHSa h S m -> (forall a, KHSa h S (f a)) -> KHSa h S (bindD m f).
  Proof. intros A B m f h S Hm Hf. eapply dT_bind; [exact Hm| intros a; exact (Hf a)]. Qed.
  Lemma KHSa_get : forall h S, KHSa h S getD.
  Proof. intros h S. apply dT_get. auto. Qed.
  Lemma KHSa_modify : forall f h S, (forall d : DS, d_h (f d) = d_h d) -> (forall d : DS, zt_sys (d_t (f d)) = zt_sys (d_t d)) ->
    KHSa h S (modifyD f).
  Proof. intros f h S Hh Hs. apply dT_modify. intros d [E1 E2]. rewrite Hh, Hs. split; assumption. Qed.
  Lemma KHSa_pure : forall {A} (f : DS -> A * DS) h S, (forall d, d_h (snd (f d)) = d_h d) ->
    (forall d, zt_sys (d_t (snd (f d))) = zt_sys (d_t d)) -> KHSa h S (pureD f).
  Proof. intros A f h S Hh Hs. apply dT_pure. intros d [E1 E2]. rewrite Hh, Hs. split; assumption. Qed.
  Lemma KHSa_liftP : forall {A} (ma : Monad.M St A) h S, KHSa h S (liftP ma).
  Proof. intros A ma h S. apply dT_liftP. auto. Qed.
  Lemma KHSa_unr : forall {A} h S, KHSa h S (unrD (A:=A)).
  Proof. intros A h S. apply dT_unr. Qed.
  Lemma KHSa_if : forall {A} (b : bool) (m1 m2 : MD A) h S, KHSa h S m1 -> KHSa h S m2 -> KHSa h S (if b then m1 else m2).
  Proof. intros A [|] m1 m2 h S H1 H2; assumption. Qed.
   
  Lemma KHSa_tget : forall {B} (k : zt -> MD B) h S, (forall t, zt_sys t = S -> KHSa h S (k t)) ->
    KHSa h S (bindD (tget (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)) k).
  Proof.
    intros B k h S H. unfold tget.
    eapply dT_bind with (R := fun t (d : DS) => t = d_t d /\ d_h d = h /\ zt_sys (d_t d) = S).
    - apply dT_pure. intros d [E1 E2]. cbn. auto.
    - intros t d s (-> & E1 & E2). exact (H (d_t d) E2 d s (conj E1 E2)).
  Qed.
   
  Lemma KHSa_tput : forall t h S, zt_sys t = S -> KHSa h S (tput (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) t).
  Proof. intros t h S Ht. unfold tput, DslPrimD.modify. apply dT_modify. intros d [E1 E2]. cbn. split; [exact E1| exact Ht]. Qed.

   
  Lemma KW_ret : forall {A} (a : A), KW (retD a).
  Proof. intros A a. apply dT_ret. auto. Qed.
  Lemma KW_bind : forall {A B} (m : MD A) (f : A -> MD B), KW m -> (forall a, KW (f a)) -> KW (bindD m f).
  Proof. intros A B m f Hm Hf. eapply dT_bind; [exact Hm| intros a; exact (Hf a)]. Qed.
  Lemma KW_get : KW getD.
  Proof. apply dT_get. auto. Qed.
  Lemma KW_unr : forall {A}, KW (unrD (A:=A)).
  Proof. intros A. apply dT_unr. Qed.
  Lemma KW_if : forall {A} (b : bool) (m1 m2 : MD A), KW m1 -> KW m2 -> KW (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
   
  Lemma KW_at : forall {A} (m : MD A),
    (forall d0 : DS, I (zt_sys (d_t d0)) -> okg d0 ->
       dT (fun d => d = d0) m (fun _ d => I (zt_sys (d_t d)) /\ okg d)) -> KW m.
  Proof. intros A m H. apply dT_at. intros d0 [W0 O0]. exact (H d0 W0 O0). Qed.
   
  Lemma KW_modify_set : forall i (e : DS -> handle zobj),
    (forall d g, h_p (e d) = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g) ->
    KW (modifyD (fun d => sd_h d (set_nthN i (d_h d) (e d)))).
  Proof.
    intros i e He. apply dT_modify. intros d [W O]. split.
    - destruct d. exact W.
    - apply okg_set; [exact O| apply He].
  Qed.
End Logic.

 
Ltac khs_side :=
  intros; cbn beta iota zeta;
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b
         | |- context [match ?x with _ => _ end] => destruct x
         end; reflexivity.
Ltac khs_step :=
  first [ apply KHSa_ret | apply KHSa_tget; intros ? ?
        | apply KHSa_bind; [| intros] | apply KHSa_get | apply KHSa_liftP | apply KHSa_unr | apply KHSa_if
        | apply KHSa_tput; cbn; congruence
        | apply KHSa_modify; khs_side | apply KHSa_pure; khs_side
        | lazymatch goal with |- KHSa _ _ (match ?x with _ => _ end) => destruct x end ].
Ltac khs_start := intros ?h ?S.

Section Prims.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Variable L : dsl_limits.

   
  Lemma KHS_u8 : KHS (dsl_u8 (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)).
  Proof. khs_start. unfold dsl_u8. khs_step. Qed.
  Lemma KHS_u16 : KHS (dsl_u16 (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)).
  Proof. khs_start. unfold dsl_u16, DslPrimD.ret. repeat first [apply KHSa_of, KHS_u8 | khs_step]. Qed.
  Lemma KHS_u32 : KHS (dsl_u32 (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)).
  Proof. khs_start. unfold dsl_u32, DslPrimD.ret. repeat first [apply KHSa_of, KHS_u16 | khs_step]. Qed.
  Lemma KHS_flag : KHS (dsl_flag (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)).
  Proof. khs_start. unfold dsl_flag, DslPrimD.ret, DslPrimD.modify. repeat first [apply KHSa_of, KHS_u8 | khs_step]. Qed.
  Lemma KHS_choice : forall n, KHS (dsl_choice (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) n).
  Proof. intros n. khs_start. unfold dsl_choice, DslPrimD.ret. repeat first [apply KHSa_of, KHS_u8 | khs_step]. Qed.
  Lemma KHS_bounded : forall cap, KHS (dsl_bounded (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) L cap).
  Proof. intros cap. khs_start. unfold dsl_bounded, DslPrimD.ret. repeat first [apply KHSa_of, KHS_u16 | khs_step]. Qed.
  Lemma KHS_take : forall cap, KHS (dsl_take (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) L cap).
  Proof. intros cap. khs_start. unfold dsl_take. repeat first [apply KHSa_of, KHS_bounded | khs_step]. Qed.
  Lemma KHS_fill : forall n, KHS (dsl_fill (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) n).
  Proof. intros n. khs_start. unfold dsl_fill. khs_step. Qed.
   
  Lemma KHS_zalloc : forall n, KHS (dsl_zalloc (T:=zt) (H:=zobj) dmalloc L n).
  Proof. intros n. khs_start. unfold dsl_zalloc, DslPrimD.ret, DslPrimD.modify. repeat khs_step. Qed.
  Lemma KHS_dup : forall p extra, KHS (dsl_dup (T:=zt) (H:=zobj) dmalloc L p extra).
  Proof. intros p extra. khs_start. unfold dsl_dup, DslPrimD.ret. repeat first [apply KHSa_of, KHS_zalloc | khs_step]. Qed.
  Lemma KHS_cstr : forall cap, KHS (dsl_cstr (T:=zt) (H:=zobj) dmalloc L cap).
  Proof. intros cap. khs_start. unfold dsl_cstr. apply KHSa_bind; [apply KHSa_of, KHS_take| intros p; apply KHSa_of, KHS_dup]. Qed.
   
  Lemma KHS_vnote_v : forall fold line, KHS (dsl_vnote_v (ptr:=ptr) (T:=zt) (H:=zobj) get_so set_so L fold line).
  Proof. intros fold line. khs_start. unfold dsl_vnote_v, emitD, DslPrimD.ret, DslPrimD.modify. repeat khs_step. Qed.
  Lemma KHS_note : forall line, KHS (dsl_note (ptr:=ptr) (T:=zt) (H:=zobj) get_so set_so L line).
  Proof. intros line. apply KHS_vnote_v. Qed.
  Lemma KHS_report : forall what rc p, KHS (dsl_report (ptr:=ptr) (T:=zt) (H:=zobj) get_so set_so L what rc p).
  Proof. intros what rc p. apply KHS_vnote_v. Qed.
   
  Lemma KHS_tget : KHS (tget (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)).
  Proof. khs_start. unfold tget. khs_step. Qed.
   
  Lemma KHS_handle_at : forall slot, KHS (handle_at (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) slot).
  Proof. intros slot. khs_start. unfold handle_at. khs_step. Qed.
  Lemma KHS_hget : forall kind, KHS (dsl_hget (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) L kind).
  Proof. intros kind. khs_start. unfold dsl_hget. repeat first [apply KHSa_of, KHS_choice | khs_step]. Qed.
   
  Lemma KHS_replay : forall log, KHS (replayD (T:=zt) (H:=zobj) dmalloc dfree log).
  Proof.
    intros log. khs_start.
    induction log as [|[b req|t|b] log IH]; cbn [replayD]; unfold DslPrimD.ret, DslPrimD.modify.
    - khs_step.
    - repeat first [exact IH | khs_step].
    - exact IH.
    - repeat first [exact IH | khs_step].
  Qed.
  Lemma KHS_zlift : forall {A} req garb (m : zhooks zghost -> SM zghost A),
    KHS (ZHooksD.zliftD (T:=zt) (H:=zobj) dmalloc dfree req garb m).
  Proof.
    intros A req garb m. khs_start. unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify.
    apply KHSa_bind; [apply KHSa_get| intros d]. destruct (m _ _) as [[a g]|bs k|code|k]; repeat first [apply KHSa_of, KHS_replay | khs_step].
  Qed.
   
  Lemma KHS_zliftZC : forall {A} req garb m, KHS (@ZHooksS.zliftZC St ptr dmalloc dfree A req garb m).
  Proof.
    intros A req garb m. khs_start. unfold ZHooksS.zliftZC, DslPrimD.ret, DslPrimD.modify.
    apply KHSa_bind; [apply KHSa_get| intros d]. destruct (m _ _) as [[a g]|bs k|code|k]; repeat first [apply KHSa_of, KHS_replay | khs_step].
  Qed.
  Lemma KHS_refuse : forall {A}, KHS (refuseD (ptr:=ptr) get_so set_so (A:=A)).
  Proof. intros A. khs_start. unfold refuseD. apply KHSa_bind; [apply KHSa_liftP| intros []]. Qed.
End Prims.
