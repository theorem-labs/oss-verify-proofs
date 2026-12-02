(*         (C, the arm budget;                    ): model-level tools for [BudDef.dbud] over the D-programs.
   [dT P m Q]: from any state in P, EVERY leaf of m (Keeps.tall: the unreachable leaf is free) ends in Q. [hrel d d']:
   every def payload of d' is one of d (so d' keeps every budget d has). [KH m]: m keeps the handle table; [KR m]: m keeps
   [hrel] to any base. The VM's own primitives (cursor, filler, arena, output, schedule, the zmodel lift, the
   destructors) are KH; clearing a slot or filing a non-def payload is KR. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD DslZlibD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export BudDef.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma tall_true : forall {R} (t : itree node (exc R)), tall (fun _ => True) t.
Proof. induction t as [[|r]|n k IH]; cbn; auto. Qed.

Lemma nth_set_nth_cases {A} : forall (l : list A) i j v d,
  nth j (set_nth i l v) d = v \/ nth j (set_nth i l v) d = nth j l d.
Proof.
  induction l as [|x l IH]; intros [|i] [|j] v d; cbn; first [right; reflexivity | left; reflexivity | apply IH].
Qed.
Lemma nthN_set_nthN_cases {A} : forall (l : list A) i j v d,
  nthN j (set_nthN i l v) d = v \/ nthN j (set_nthN i l v) d = nthN j l d.
Proof. intros l i j v d. rewrite !nthN_nth, set_nthN_set_nth. apply nth_set_nth_cases. Qed.

Section Logic.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).

  Definition dT {A} (P : DS -> Prop) (m : MD A) (Q : A -> DS -> Prop) : Prop :=
    forall d s, P d -> tall (fun p : (A * DS) * St => Q (fst (fst p)) (snd (fst p))) (m d s).

  Lemma dT_ret : forall {A} (a : A) (P : DS -> Prop) Q, (forall d, P d -> Q a d) -> dT P (retD a) Q.
  Proof. intros A a P Q H d s HP. exact (H d HP). Qed.
  Lemma dT_bind : forall {A B} (m : MD A) (f : A -> MD B) P (R : A -> DS -> Prop) Q,
    dT P m R -> (forall a, dT (R a) (f a) Q) -> dT P (bindD m f) Q.
  Proof.
    intros A B m f P R Q Hm Hf d s HP. unfold bindD, mbind. eapply tall_ebind; [exact (Hm d s HP)|].
    intros [[a d1] s1] HR. cbn in HR |- *. exact (Hf a d1 s1 HR).
  Qed.
  Lemma dT_conseq : forall {A} (m : MD A) (P P' : DS -> Prop) (Q Q' : A -> DS -> Prop),
    dT P m Q -> (forall d, P' d -> P d) -> (forall a d, Q a d -> Q' a d) -> dT P' m Q'.
  Proof. intros A m P P' Q Q' H HP HQ d s H'. eapply tall_mono; [exact (H d s (HP d H'))|]. intros p Hp. apply HQ. exact Hp. Qed.
  (** fix the entry state *)
  Lemma dT_at : forall {A} (m : MD A) (P : DS -> Prop) Q, (forall d0, P d0 -> dT (fun d => d = d0) m Q) -> dT P m Q.
  Proof. intros A m P Q H d s HP. exact (H d HP d s eq_refl). Qed.
  Lemma dT_get : forall (P : DS -> Prop) Q, (forall d, P d -> Q d d) -> dT P getD Q.
  Proof. intros P Q H d s HP. exact (H d HP). Qed.
  Lemma dT_modify : forall (f : DS -> DS) (P : DS -> Prop) Q, (forall d, P d -> Q tt (f d)) -> dT P (modifyD f) Q.
  Proof. intros f P Q H d s HP. exact (H d HP). Qed.
  Lemma dT_pure : forall {A} (f : DS -> A * DS) (P : DS -> Prop) Q, (forall d, P d -> Q (fst (f d)) (snd (f d))) -> dT P (pureD f) Q.
  Proof. intros A f P Q H d s HP. exact (H d HP). Qed.
  Lemma dT_liftP : forall {A} (ma : Monad.M St A) (P : DS -> Prop) Q, (forall a d, P d -> Q a d) -> dT P (liftP ma) Q.
  Proof.
    intros A ma P Q H d s HP. unfold liftP, mbind. eapply tall_ebind; [apply tall_true|].
    intros [a s1] _. exact (H a d HP).
  Qed.
  Lemma dT_unr : forall {A} (P : DS -> Prop) (Q : A -> DS -> Prop), dT P unrD Q.
  Proof. intros A P Q d s HP. exact I. Qed.
  Lemma dT_if : forall {A} (b : bool) (m1 m2 : MD A) P Q, dT P m1 Q -> dT P m2 Q -> dT P (if b then m1 else m2) Q.
  Proof. intros A [|] m1 m2 P Q H1 H2; assumption. Qed.

  (* ------------------------------------------------------------------- *)
  (** *** the handle relation and the two frame classes *)
  (* ------------------------------------------------------------------- *)
  Definition hrel (d d' : DS) : Prop :=
    forall i z ds, h_p (nthN i (d_h d') h_empty) = Some (ZO_def z ds) ->
      exists j, h_p (nthN j (d_h d) h_empty) = Some (ZO_def z ds).

  Lemma hrel_refl : forall d, hrel d d.
  Proof. intros d i z ds E. exists i. exact E. Qed.
  Lemma hrel_trans : forall d1 d2 d3, hrel d1 d2 -> hrel d2 d3 -> hrel d1 d3.
  Proof. intros d1 d2 d3 A B i z ds E. destruct (B i z ds E) as [j Ej]. exact (A j z ds Ej). Qed.
  Lemma hrel_eqh : forall d0 d d', hrel d0 d -> d_h d' = d_h d -> hrel d0 d'.
  Proof. intros d0 d d' H E i z ds Hs. rewrite E in Hs. exact (H i z ds Hs). Qed.
  (** filing a non-def entry (or clearing a slot) *)
  Lemma hrel_set_nondef : forall d0 d i e, hrel d0 d -> (forall z ds, h_p e <> Some (ZO_def z ds)) ->
    hrel d0 (sd_h d (set_nthN i (d_h d) e)).
  Proof.
    intros d0 d i e H Ne j z ds Hs. cbn [d_h sd_h] in Hs || idtac.
    destruct d. cbn in Hs.
    destruct (nthN_set_nthN_cases d_h i j e h_empty) as [E|E]; rewrite E in Hs; [exfalso; exact (Ne z ds Hs)|].
    exact (H j z ds Hs).
  Qed.
  Lemma dbud_hrel : forall B (d d' : DS), dbud B d -> hrel d d' -> dbud B d'.
  Proof. intros B d d' H R i z ds E. destruct (R i z ds E) as [j Ej]. exact (H j z ds Ej). Qed.
  (** filing a def entry whose stream is inside the budget *)
  Lemma dbud_set : forall B (d : DS) i e, dbud B d ->
    (forall z ds, h_p e = Some (ZO_def z ds) -> ds_strstart ds - ds_block_start ds + ds_lookahead ds <= B) ->
    dbud B (sd_h d (set_nthN i (d_h d) e)).
  Proof.
    intros B d i e H He j z ds Hs. destruct d. cbn in Hs.
    destruct (nthN_set_nthN_cases d_h i j e h_empty) as [E|E]; rewrite E in Hs; [exact (He z ds Hs)| exact (H j z ds Hs)].
  Qed.

  Definition KH {A} (m : MD A) : Prop := forall h, dT (fun d => d_h d = h) m (fun _ d => d_h d = h).
  Definition KR {A} (m : MD A) : Prop := forall d0, dT (hrel d0) m (fun _ => hrel d0).

  Lemma KH_KR : forall {A} (m : MD A), KH m -> KR m.
  Proof.
    intros A m H d0. apply dT_at. intros d1 R1. eapply dT_conseq; [exact (H (d_h d1))| intros d ->; reflexivity|].
    intros a d E. exact (hrel_eqh d0 d1 d R1 E).
  Qed.
  Lemma KH_ret : forall {A} (a : A), KH (retD a).
  Proof. intros A a h. apply dT_ret. auto. Qed.
  Lemma KH_bind : forall {A B} (m : MD A) (f : A -> MD B), KH m -> (forall a, KH (f a)) -> KH (bindD m f).
  Proof. intros A B m f Hm Hf h. eapply dT_bind; [exact (Hm h)| intros a; exact (Hf a h)]. Qed.
  Lemma KH_get : KH getD.
  Proof. intros h. apply dT_get. auto. Qed.
  Lemma KH_modify : forall f, (forall d : DS, d_h (f d) = d_h d) -> KH (modifyD f).
  Proof. intros f Hf h. apply dT_modify. intros d E. rewrite Hf. exact E. Qed.
  Lemma KH_pure : forall {A} (f : DS -> A * DS), (forall d, d_h (snd (f d)) = d_h d) -> KH (pureD f).
  Proof. intros A f Hf h. apply dT_pure. intros d E. rewrite Hf. exact E. Qed.
  Lemma KH_liftP : forall {A} (ma : Monad.M St A), KH (liftP ma).
  Proof. intros A ma h. apply dT_liftP. auto. Qed.
  Lemma KH_unr : forall {A}, KH (unrD (A:=A)).
  Proof. intros A h. apply dT_unr. Qed.
  Lemma KH_if : forall {A} (b : bool) (m1 m2 : MD A), KH m1 -> KH m2 -> KH (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.

  Lemma KR_bind : forall {A B} (m : MD A) (f : A -> MD B), KR m -> (forall a, KR (f a)) -> KR (bindD m f).
  Proof. intros A B m f Hm Hf d0. eapply dT_bind; [exact (Hm d0)| intros a; exact (Hf a d0)]. Qed.
  Lemma KR_if : forall {A} (b : bool) (m1 m2 : MD A), KR m1 -> KR m2 -> KR (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
  Lemma KR_modify_set : forall i (e : DS -> handle zobj), (forall d z ds, h_p (e d) <> Some (ZO_def z ds)) ->
    KR (modifyD (fun d => sd_h d (set_nthN i (d_h d) (e d)))).
  Proof. intros i e Ne d0. apply dT_modify. intros d R. apply hrel_set_nondef; [exact R| apply Ne]. Qed.

  (** a KR program keeps every budget *)
  Lemma KR_dbud : forall {A} (m : MD A) B, KR m -> dT (dbud B) m (fun _ => dbud B).
  Proof.
    intros A m B H. apply dT_at. intros d0 B0. eapply dT_conseq; [exact (H d0)| intros d ->; apply hrel_refl|].
    intros a d R. exact (dbud_hrel B d0 d B0 R).
  Qed.
End Logic.

(** the side goals of [KH_modify] / [KH_pure]: a record update off the handle table, through the program's matches *)
Ltac kh_side :=
  intros; cbn beta iota zeta;
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b
         | |- context [match ?x with _ => _ end] => destruct x
         end; reflexivity.
Ltac kh_step :=
  first [ apply KH_ret | apply KH_bind; [| intros] | apply KH_get | apply KH_liftP | apply KH_unr | apply KH_if
        | apply KH_modify; kh_side | apply KH_pure; kh_side
        | lazymatch goal with |- KH (match ?x with _ => _ end) => destruct x end ].

Section Prims.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Variable L : dsl_limits.

  (* the cursor and the filler *)
  Lemma KH_u8 : KH (dsl_u8 (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)).
  Proof. unfold dsl_u8. kh_step. Qed.
  Lemma KH_u16 : KH (dsl_u16 (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)).
  Proof. unfold dsl_u16, DslPrimD.ret. repeat first [apply KH_u8 | kh_step]. Qed.
  Lemma KH_u32 : KH (dsl_u32 (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)).
  Proof. unfold dsl_u32, DslPrimD.ret. repeat first [apply KH_u16 | kh_step]. Qed.
  Lemma KH_flag : KH (dsl_flag (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)).
  Proof. unfold dsl_flag, DslPrimD.ret, DslPrimD.modify. repeat first [apply KH_u8 | kh_step]. Qed.
  Lemma KH_choice : forall n, KH (dsl_choice (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) n).
  Proof. intros n. unfold dsl_choice, DslPrimD.ret. repeat first [apply KH_u8 | kh_step]. Qed.
  Lemma KH_bounded : forall cap, KH (dsl_bounded (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) L cap).
  Proof. intros cap. unfold dsl_bounded, DslPrimD.ret. repeat first [apply KH_u16 | kh_step]. Qed.
  Lemma KH_take : forall cap, KH (dsl_take (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) L cap).
  Proof. intros cap. unfold dsl_take. repeat first [apply KH_bounded | kh_step]. Qed.
  Lemma KH_fill : forall n, KH (dsl_fill (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) n).
  Proof. intros n. unfold dsl_fill. kh_step. Qed.

  (* the arena *)
  Lemma KH_zalloc : forall n, KH (dsl_zalloc (T:=zt) (H:=zobj) dmalloc L n).
  Proof. intros n. unfold dsl_zalloc, DslPrimD.ret, DslPrimD.modify. repeat kh_step. Qed.
  Lemma KH_dup : forall p extra, KH (dsl_dup (T:=zt) (H:=zobj) dmalloc L p extra).
  Proof. intros p extra. unfold dsl_dup, DslPrimD.ret. repeat first [apply KH_zalloc | kh_step]. Qed.
  Lemma KH_cstr : forall cap, KH (dsl_cstr (T:=zt) (H:=zobj) dmalloc L cap).
  Proof. intros cap. unfold dsl_cstr. repeat first [apply KH_take | apply KH_dup | kh_step]. Qed.

  (* the output *)
  Lemma KH_vnote_v : forall fold line, KH (dsl_vnote_v (ptr:=ptr) (T:=zt) (H:=zobj) get_so set_so L fold line).
  Proof. intros fold line. unfold dsl_vnote_v, emitD, DslPrimD.ret, DslPrimD.modify. repeat kh_step. Qed.
  Lemma KH_note : forall line, KH (dsl_note (ptr:=ptr) (T:=zt) (H:=zobj) get_so set_so L line).
  Proof. intros line. apply KH_vnote_v. Qed.
  Lemma KH_report : forall what rc p, KH (dsl_report (ptr:=ptr) (T:=zt) (H:=zobj) get_so set_so L what rc p).
  Proof. intros what rc p. apply KH_vnote_v. Qed.

  (* the schedule and the project state *)
  Lemma KH_tget : KH (tget (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)).
  Proof. unfold tget. kh_step. Qed.
  Lemma KH_tput : forall t, KH (tput (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) t).
  Proof. intros t. unfold tput, DslPrimD.modify. kh_step. Qed.

  (* the handle reads *)
  Lemma KH_handle_at : forall slot, KH (handle_at (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) slot).
  Proof. intros slot. unfold handle_at. kh_step. Qed.
  Lemma KH_hget : forall kind, KH (dsl_hget (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) L kind).
  Proof. intros kind. unfold dsl_hget. repeat first [apply KH_choice | kh_step]. Qed.

  (* the zmodel lift and the destructors *)
  Lemma KH_replay : forall log, KH (replayD (T:=zt) (H:=zobj) dmalloc dfree log).
  Proof.
    induction log as [|[b req|t|b] log IH]; cbn [replayD]; unfold DslPrimD.ret, DslPrimD.modify.
    - kh_step.
    - repeat first [exact IH | kh_step].
    - exact IH.
    - repeat first [exact IH | kh_step].
  Qed.
  Lemma KH_zlift : forall {A} req garb (m : zhooks zghost -> SM zghost A),
    KH (ZHooksD.zliftD (T:=zt) (H:=zobj) dmalloc dfree req garb m).
  Proof.
    intros A req garb m. unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify.
    apply KH_bind; [apply KH_get| intros d]. destruct (m _ _) as [[a g]|bs k|code|k]; repeat first [apply KH_replay | kh_step].
  Qed.
  Lemma KH_kill : forall kind p n,
    KH (z_killD (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) kind p n).
  Proof.
    intros kind p n. unfold z_killD, zkillD_def, zkillD_inf, DslPrimD.ret.
    destruct p as [[bs|bs|z ds|z st]|]; repeat first [apply KH_zlift | kh_step].
  Qed.
  Lemma KH_refuse : forall {A}, KH (refuseD (ptr:=ptr) get_so set_so (A:=A)).
  Proof. intros A. unfold refuseD. apply KH_bind; [apply KH_liftP| intros []]. Qed.

  (* the handle writes *)
  Lemma KR_hclear : forall slot, KR (dsl_hclear (St:=St) (z_killD (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree)) slot).
  Proof.
    intros slot. unfold dsl_hclear, DslPrimD.ret, DslPrimD.modify.
    apply KR_bind; [apply KH_KR, KH_handle_at| intros e].
    apply KR_if; [apply KH_KR, KH_ret|].
    apply KR_bind; [apply (KR_modify_set slot (fun _ => h_empty)); cbn; discriminate| intros _].
    apply KH_KR, KH_kill.
  Qed.
  Lemma KR_hput : forall kind p n, (forall z ds, p <> Some (ZO_def z ds)) ->
    KR (dsl_hput (St:=St) L (z_killD (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree)) kind p n).
  Proof.
    intros kind p n Np. unfold dsl_hput, DslPrimD.ret, DslPrimD.modify.
    apply KR_bind; [apply KH_KR, KH_choice| intros slot].
    apply KR_bind; [apply KR_hclear| intros _].
    apply KR_bind; [apply (KR_modify_set slot (fun _ => {| h_kind := kind; h_p := p; h_n := n |})); cbn; intros _; exact Np| intros _].
    apply KH_KR, KH_ret.
  Qed.
  Lemma KR_hdrop : forall kind, KR (dsl_hdrop (St:=St) L (z_killD (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree)) kind).
  Proof.
    intros kind. unfold dsl_hdrop, DslPrimD.ret.
    apply KR_bind; [apply KH_KR, KH_choice| intros start].
    apply KR_bind; [apply KH_KR, KH_get| intros d].
    destruct (hscan _ _ _ _ _ _); [| apply KH_KR, KH_ret].
    apply KR_bind; [apply KR_hclear| intros _]. apply KH_KR, KH_ret.
  Qed.
End Prims.
