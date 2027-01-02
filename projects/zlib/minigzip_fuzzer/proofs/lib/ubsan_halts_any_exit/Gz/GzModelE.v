(** * Gz.GzModelE — facts of the write path's model results, added to an [implM] post (HNE-3    ,         2026-11-03)

                   22:20Z (ii): gz_init's -1 sets err. That is a fact of the model alone: every -1 of [gz_init]
    comes out of [gz_error(Z_MEM_ERROR)], whatever the allocator answers. [MALL m P]: every result [m] returns
    meets [P]; [implM_all] adds such a fact to a machine run's post, so a contract's post can be strengthened
    without walking the machine code again. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** Every leaf of a tree meets [P]. *)
Fixpoint all_ret {R} (P : R -> Prop) (t : itree node R) : Prop :=
  match t with
  | Ret r => P r
  | Vis _ k => forall rsp, all_ret P (k rsp)
  | Pick k => forall bs, all_ret P (k bs)
  end.

Lemma all_ret_bind : forall {A B} (Q : A -> Prop) (P : B -> Prop) (t : itree node A) (f : A -> itree node B),
  all_ret Q t -> (forall a, Q a -> all_ret P (f a)) -> all_ret P (bind node t f).
Proof.
  intros A B Q P t f. induction t as [r|n k IH|k IH]; intros Ht Hf; cbn in *.
  - exact (Hf r Ht).
  - intros rsp. apply IH; [apply Ht | exact Hf].
  - intros bs. apply IH; [apply Ht | exact Hf].
Qed.

Lemma all_ret_true : forall {R} (t : itree node R), all_ret (fun _ => True) t.
Proof. intros R t. induction t as [r|n k IH|k IH]; cbn; [exact I | exact IH | exact IH]. Qed.

(** A fact of every leaf, added to [impl]'s post. *)
Lemma impl_all : forall segs an {R} (t : itree node R) (Q : R -> machine_state -> Prop) (P : R -> Prop) ms,
  impl segs an t Q ms -> all_ret P t -> impl segs an t (fun r ms' => Q r ms' /\ P r) ms.
Proof.
  intros segs an R t Q P. induction t as [r|n k IH|k IH]; intros ms H HA; cbn in *.
  - eapply evt_mono; [exact H|]. intros ms' Hq. exact (conj Hq HA).
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. apply IH; [apply Hk | apply HA].
  - destruct H as [bs H]. exists bs. apply IH; [exact H | apply HA].
Qed.

Section Model.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : @M St A) (k : A -> @M St B), gbind gops c k = mbind c k.

Definition okP {A} (P : A -> Prop) (x : exc (A * St)) : Prop := match x with Ok (a, _) => P a | Unr => True end.
Definition MALL {A} (m : @M St A) (P : A -> Prop) : Prop := forall s, all_ret (okP P) (m s).

Lemma MALL_ret : forall {A} (a : A) (P : A -> Prop), P a -> MALL (mret a) P.
Proof. intros A a P H s. exact H. Qed.

Lemma MALL_gret : forall {A} (a : A) (P : A -> Prop), P a -> MALL (gret gops a) P.
Proof. intros A a P H. rewrite gret_mret. exact (MALL_ret a P H). Qed.

Lemma MALL_any : forall {A} (m : @M St A), MALL m (fun _ => True).
Proof.
  intros A m s. generalize (m s) as t. intros t. induction t as [x|n k IH|k IH]; cbn.
  - destruct x as [|[a s']]; exact I.
  - exact IH.
  - exact IH.
Qed.

Lemma MALL_bind : forall {A B} (m : @M St A) (k : A -> @M St B) (Q : A -> Prop) (P : B -> Prop),
  MALL m Q -> (forall a, Q a -> MALL (k a) P) -> MALL (mbind m k) P.
Proof.
  intros A B m k Q P Hm Hk s. unfold mbind, ebind. apply (all_ret_bind (okP Q)); [apply Hm|].
  intros [|[a s1]] Ha; cbn; [exact I | exact (Hk a Ha s1)].
Qed.

Lemma MALL_gbind : forall {A B} (m : @M St A) (k : A -> @M St B) (Q : A -> Prop) (P : B -> Prop),
  MALL m Q -> (forall a, Q a -> MALL (k a) P) -> MALL (gbind gops m k) P.
Proof. intros A B m k Q P Hm Hk. rewrite gbind_mbind. exact (MALL_bind m k Q P Hm Hk). Qed.

Lemma MALL_gbind_any : forall {A B} (m : @M St A) (k : A -> @M St B) (P : B -> Prop),
  (forall a, MALL (k a) P) -> MALL (gbind gops m k) P.
Proof. intros A B m k P Hk. apply (MALL_gbind m k (fun _ => True)); [apply MALL_any | intros a _; apply Hk]. Qed.

(** gz_error(Z_MEM_ERROR): err is Z_MEM_ERROR, whatever the allocator answers. *)
Lemma gz_error_memM : forall (g : G) msg, MALL (gz_error gops g Z_MEM_ERROR msg) (fun g' => g_err g' = Z_MEM_ERROR).
Proof.
  intros g msg. unfold gz_error. apply MALL_gbind_any. intros g1. cbv zeta.
  destruct msg as [m|].
  - replace (Z_MEM_ERROR =? Z_MEM_ERROR) with true by reflexivity. apply MALL_gret. reflexivity.
  - apply MALL_gret. reflexivity.
Qed.

(** gz_init's -1 sets err (Z_MEM_ERROR). *)
Lemma gz_init_errM : forall (g : G), MALL (gz_init gops g) (fun r => snd r = -1 -> g_err (fst r) <> Z_OK).
Proof.
  intros g. unfold gz_init. apply MALL_gbind_any. intros [pi|].
  2: { apply (MALL_gbind _ _ (fun g' => g_err g' = Z_MEM_ERROR)); [apply gz_error_memM|].
       intros g' E. apply MALL_gret. intros _. cbn [fst]. rewrite E. unfold Z_MEM_ERROR, Z_OK. discriminate. }
  apply MALL_gbind_any. intros inb. cbv zeta.
  destruct (_ =? 0).
  2: { apply MALL_gret. intros E. cbn in E. discriminate E. }
  apply MALL_gbind_any. intros [po|].
  2: { apply MALL_gbind_any. intros _.
       apply (MALL_gbind _ _ (fun g' => g_err g' = Z_MEM_ERROR)); [apply gz_error_memM|].
       intros g' E. apply MALL_gret. intros _. cbn [fst]. rewrite E. unfold Z_MEM_ERROR, Z_OK. discriminate. }
  apply MALL_gbind_any. intros outb. cbv zeta.
  apply MALL_gbind_any. intros [d|e].
  - apply MALL_gret. intros E. cbn in E. discriminate E.
  - apply MALL_gbind_any. intros _. apply MALL_gbind_any. intros _.
    apply (MALL_gbind _ _ (fun g' => g_err g' = Z_MEM_ERROR)); [apply gz_error_memM|].
    intros g' E. apply MALL_gret. intros _. cbn [fst]. rewrite E. unfold Z_MEM_ERROR, Z_OK. discriminate.
Qed.

(** gz_error(Z_MEM_ERROR) keeps the size too. *)
Lemma gz_error_memM2 : forall (g : G) msg,
  MALL (gz_error gops g Z_MEM_ERROR msg) (fun g' => g_err g' = Z_MEM_ERROR /\ g_size g' = g_size g).
Proof.
  intros g msg. unfold gz_error. apply (MALL_gbind _ _ (fun g1 => g_size g1 = g_size g)).
  { destruct (g_msg g) as [[p bs]|].
    - apply MALL_gbind_any. intros _. apply MALL_gret. reflexivity.
    - apply MALL_gret. reflexivity. }
  intros g1 E1. cbv zeta. destruct msg as [m|].
  (* 1.4 (O5): gz_error no longer clears x.have, so there is no (err == Z_OK || err == Z_BUF_ERROR) case *)
  - replace (Z_MEM_ERROR =? Z_MEM_ERROR) with true by reflexivity. apply MALL_gret.
    split; [reflexivity|]. exact E1.
  - apply MALL_gret. split; [reflexivity|]. exact E1.
Qed.

(** gz_init's -1 sets err and keeps the size (0 at its entry). *)
Lemma gz_init_errM2 : forall (g : G),
  MALL (gz_init gops g) (fun r => snd r = -1 -> g_err (fst r) <> Z_OK /\ g_size (fst r) = g_size g).
Proof.
  intros g. unfold gz_init. apply MALL_gbind_any. intros [pi|].
  2: { apply (MALL_gbind _ _ (fun g' => g_err g' = Z_MEM_ERROR /\ g_size g' = g_size g)); [apply gz_error_memM2|].
       intros g' [E Es]. apply MALL_gret. intros _. cbn [fst].
       split; [rewrite E; unfold Z_MEM_ERROR, Z_OK; discriminate | exact Es]. }
  apply MALL_gbind_any. intros inb. cbv zeta.
  destruct (_ =? 0).
  2: { apply MALL_gret. intros E. cbn in E. discriminate E. }
  apply MALL_gbind_any. intros [po|].
  2: { apply MALL_gbind_any. intros _.
       apply (MALL_gbind _ _ (fun g' => g_err g' = Z_MEM_ERROR /\ g_size g' = g_size (set_in (mkBuf (Some pi) inb) g)));
         [apply gz_error_memM2|].
       intros g' [E Es]. apply MALL_gret. intros _. cbn [fst].
       split; [rewrite E; unfold Z_MEM_ERROR, Z_OK; discriminate | rewrite Es; reflexivity]. }
  apply MALL_gbind_any. intros outb. cbv zeta.
  apply MALL_gbind_any. intros [d|e].
  - apply MALL_gret. intros E. cbn in E. discriminate E.
  - apply MALL_gbind_any. intros _. apply MALL_gbind_any. intros _.
    apply (MALL_gbind _ _ (fun g' => g_err g' = Z_MEM_ERROR
                                   /\ g_size g' = g_size (set_out (mkBuf (Some po) outb) (set_in (mkBuf (Some pi) inb) g))));
      [apply gz_error_memM2|].
    intros g' [E Es]. apply MALL_gret. intros _. cbn [fst].
    split; [rewrite E; unfold Z_MEM_ERROR, Z_OK; discriminate | rewrite Es; reflexivity].
Qed.

(** gz_init's -1: err is Z_MEM_ERROR (so neither Z_OK nor Z_BUF_ERROR:     's [err_set]), the size kept. *)
Lemma gz_init_errM3 : forall (g : G),
  MALL (gz_init gops g) (fun r => snd r = -1 -> g_err (fst r) = Z_MEM_ERROR /\ g_size (fst r) = g_size g).
Proof.
  intros g. unfold gz_init. apply MALL_gbind_any. intros [pi|].
  2: { apply (MALL_gbind _ _ (fun g' => g_err g' = Z_MEM_ERROR /\ g_size g' = g_size g)); [apply gz_error_memM2|].
       intros g' [E Es]. apply MALL_gret. intros _. cbn [fst]. split; [exact E | exact Es]. }
  apply MALL_gbind_any. intros inb. cbv zeta.
  destruct (_ =? 0).
  2: { apply MALL_gret. intros E. cbn in E. discriminate E. }
  apply MALL_gbind_any. intros [po|].
  2: { apply MALL_gbind_any. intros _.
       apply (MALL_gbind _ _ (fun g' => g_err g' = Z_MEM_ERROR /\ g_size g' = g_size (set_in (mkBuf (Some pi) inb) g)));
         [apply gz_error_memM2|].
       intros g' [E Es]. apply MALL_gret. intros _. cbn [fst]. split; [exact E | rewrite Es; reflexivity]. }
  apply MALL_gbind_any. intros outb. cbv zeta.
  apply MALL_gbind_any. intros [d|e].
  - apply MALL_gret. intros E. cbn in E. discriminate E.
  - apply MALL_gbind_any. intros _. apply MALL_gbind_any. intros _.
    apply (MALL_gbind _ _ (fun g' => g_err g' = Z_MEM_ERROR
                                   /\ g_size g' = g_size (set_out (mkBuf (Some po) outb) (set_in (mkBuf (Some pi) inb) g))));
      [apply gz_error_memM2|].
    intros g' [E Es]. apply MALL_gret. intros _. cbn [fst]. split; [exact E | rewrite Es; reflexivity].
Qed.

End Model.

(** A fact of every model result, added to a machine run's post. *)
Lemma implM_all : forall segs {St A} (m : @M St A) s (Q : A -> St -> machine_state -> Prop) (P : A -> Prop) ms,
  implM segs m s Q ms -> MALL m P -> implM segs m s (fun a s' ms' => Q a s' ms' /\ P a) ms.
Proof.
  intros segs St A m s Q P ms H HM. unfold implM in *.
  pose proof (impl_all segs (at_node segs) (m s) _ (okP P) ms H (HM s)) as H2.
  eapply impl_mono; [exact H2|]. intros [|[a s']] ms' [Hq Hp]; cbn in *; [exact I | exact (conj Hq Hp)].
Qed.
