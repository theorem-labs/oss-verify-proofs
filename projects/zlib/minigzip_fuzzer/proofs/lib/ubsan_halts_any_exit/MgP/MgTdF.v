(** * MgP.MgTdF —        's TD record at forced_only (            , 2026-11-03; HCALL's discharge, TL 18:31Z (a))

    [tdoF O Inv m O' P]: MgT.TdW's [tdoW] with [mspec_fo] (GzM.MSafeFO, the node relation [nstep_fo]) for [mspec]:
    for every block list [X] the caller owns, from a state with [Inv] and [GR (O ++ X)], the run of [m] over lps's
    forced_only steps is safe at every node, never reaches [Unr], and ends with [P] and [GR (O' a ++ X)].
    - [TDOF : TDOI]:        's record (Mg3.MgS3TD) at this instance, rule for rule MgT.TdInst's [TDOW];
    - [tdoF_of_W]: every [tdoW] fact is a [tdoF] fact ([mspec_fo_of]), so        's TD facts carry over;
    - [tdoF_part]: a [tdoF] fact with the post of a forced_only partial fact ([mpart_fo]: every [nstep_fo] path's
      [Ok] leaf meets it; no safety), the forced_only form of [tdo_sall]; [mpart_fo_sall] makes one of a SALL fact.
    No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzModelE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodesFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MSafeFO MOwn.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgS3TD.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require Import TdW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require KStep.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(** ** Partial facts over [nstep_fo]: every path's leaf, no safety *)

Fixpoint twp_fo {R} (t : itree node R) (mo : Model) (P : R -> Model -> Prop) : Prop :=
  match t with
  | Ret r => P r mo
  | Vis n k => forall rsp mo' evs, nstep_fo n mo rsp mo' evs -> twp_fo (k rsp) mo' P
  | Pick k => forall bs, twp_fo (k bs) mo P
  end.

Lemma twp_fo_mono : forall {R} (t : itree node R) mo (P P' : R -> Model -> Prop),
  twp_fo t mo P -> (forall r mo1, P r mo1 -> P' r mo1) -> twp_fo t mo P'.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo P P' H HP; cbn in *.
  - apply HP. exact H.
  - intros rsp mo' evs Hst. eapply IH; [exact (H rsp mo' evs Hst)| exact HP].
  - intros bs. eapply IH; [exact (H bs)| exact HP].
Qed.

Lemma twp_fo_bind : forall {A B} (t : itree node A) (f : A -> itree node B) mo (P : B -> Model -> Prop),
  twp_fo t mo (fun a mo1 => twp_fo (f a) mo1 P) -> twp_fo (ITree.bind node t f) mo P.
Proof.
  intros A B t. induction t as [r|n k IH|k IH]; intros f mo P H; cbn in *.
  - exact H.
  - intros rsp mo' evs Hst. apply IH. exact (H rsp mo' evs Hst).
  - intros bs. apply IH. exact (H bs).
Qed.

(** A safe run and a partial fact: the safe run meets both. *)
Lemma twf_twp_fo : forall {R} (t : itree node R) mo (P P' : R -> Model -> Prop),
  twf_fo t mo P -> twp_fo t mo P' -> twf_fo t mo (fun r mo1 => P r mo1 /\ P' r mo1).
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo P P' H H'; cbn in *.
  - exact (conj H H').
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. apply IH; [exact (Hk rsp mo' evs Hst)| exact (H' rsp mo' evs Hst)].
  - intros bs. apply IH; [exact (H bs)| exact (H' bs)].
Qed.

Lemma twp_fo_all : forall {R} (t : itree node R) mo (P : R -> Prop), all_ret P t -> twp_fo t mo (fun r _ => P r).
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo P H; cbn in *.
  - exact H.
  - intros rsp mo' evs _. apply IH. exact (H rsp).
  - intros bs. apply IH. exact (H bs).
Qed.

Section MPart.
Context {St : Type}.

Definition mpart_fo {A} (P : @assn St) (m : M St A) (Q : A -> @assn St) : Prop :=
  forall s mo, P s mo -> twp_fo (m s) mo (fun r mo' => match r with Unr => True | Ok p => Q (fst p) (snd p) mo' end).

Lemma mpart_fo_ret {A} (a : A) (P : @assn St) (Q : A -> @assn St) :
  (forall s mo, P s mo -> Q a s mo) -> mpart_fo P (mret a) Q.
Proof. intros H s mo HP. cbn. apply H. exact HP. Qed.

Lemma mpart_fo_bind {A B} (m : M St A) (f : A -> M St B) (P : @assn St) (Q1 : A -> @assn St) (Q : B -> @assn St) :
  mpart_fo P m Q1 -> (forall a, mpart_fo (Q1 a) (f a) Q) -> mpart_fo P (mbind m f) Q.
Proof.
  intros Hm Hf s mo HP. unfold mbind, ebind. apply twp_fo_bind.
  eapply twp_fo_mono; [exact (Hm s mo HP)|]. intros [|[a s1]] mo1 H1; cbn in *; [exact I| exact (Hf a s1 mo1 H1)].
Qed.

Lemma mpart_fo_conseq {A} (m : M St A) (P P' : @assn St) (Q Q' : A -> @assn St) :
  mpart_fo P m Q -> (forall s mo, P' s mo -> P s mo) -> (forall a s mo, Q a s mo -> Q' a s mo) -> mpart_fo P' m Q'.
Proof.
  intros Hm HP HQ s mo HP'. eapply twp_fo_mono; [exact (Hm s mo (HP _ _ HP'))|].
  intros [|[a s1]] mo1; cbn; auto.
Qed.

Lemma mpart_fo_pointwise {A} (P : @assn St) (m : M St A) (Q : A -> @assn St) :
  (forall s mo, P s mo -> mpart_fo (fun s' mo' => s' = s /\ mo' = mo) m Q) -> mpart_fo P m Q.
Proof. intros H s mo HP. apply (H s mo HP). auto. Qed.

Lemma mpart_fo_get (P : @assn St) : mpart_fo P mget (fun s' s mo => s' = s /\ P s mo).
Proof. intros s mo HP. cbn. auto. Qed.

Lemma mpart_fo_upd' (P : @assn St) (Q : unit -> @assn St) (f : St -> St) :
  (forall s mo, P s mo -> Q tt (f s) mo) -> mpart_fo P (mupd f) Q.
Proof. intros H s mo HP. cbn. apply H. exact HP. Qed.

Lemma mpart_fo_sys {A} (n : node) (dec : resp -> option A) (P : @assn St) (Q : A -> @assn St) :
  (forall s mo, P s mo -> forall rsp mo' evs, nstep_fo n mo rsp mo' evs ->
     match dec rsp with Some a => Q a s mo' | None => True end) ->
  mpart_fo P (msys n dec) Q.
Proof.
  intros H s mo HP. unfold msys. cbn. intros rsp mo' evs Hst. pose proof (H s mo HP rsp mo' evs Hst) as Hd.
  destruct (dec rsp) as [a|]; cbn; [exact Hd| exact I].
Qed.

(** A SALL fact is a partial fact, with the model left alone. *)
Lemma mpart_fo_sall {A} (Inv : St -> Prop) (m : M St A) (P : A -> St -> Prop) :
  SALL Inv m P -> mpart_fo (fun s _ => Inv s) m (fun a s _ => P a s).
Proof.
  intros H s mo HI. eapply twp_fo_mono; [exact (twp_fo_all (m s) mo _ (H s HI))|].
  intros [|[a s1]] mo1; cbn; auto.
Qed.

(** A safe run with a partial fact's post. *)
Lemma mspec_fo_part {A} (P : @assn St) (m : M St A) (Q Q' : A -> @assn St) :
  mspec_fo P m Q -> mpart_fo P m Q' -> mspec_fo P m (fun a s mo => Q a s mo /\ Q' a s mo).
Proof.
  intros H H' s mo HP. unfold etwf_fo. eapply twf_fo_mono; [exact (twf_twp_fo _ _ _ _ (H s mo HP) (H' s mo HP))|].
  intros [|[a s1]] mo1; cbn; [intros [[] _]| intros [H1 H2]; exact (conj H1 H2)].
Qed.

End MPart.

(** ** The record at forced_only *)

Lemma etwf_fo_all : forall {A St} (t : itree node (exc (A * St))) mo (Q : A * St -> Model -> Prop)
    (P' : A -> St -> Prop),
  etwf_fo t mo Q -> all_ret (okS P') t -> etwf_fo t mo (fun p mo' => Q p mo' /\ P' (fst p) (snd p)).
Proof.
  intros A St t. unfold etwf_fo. induction t as [r|n k IH|k IH]; intros mo Q P' H HA; cbn in H, HA |- *.
  - destruct r as [|[a s]]; [exact H|]. cbn in HA |- *. split; assumption.
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. apply IH; [exact (Hk rsp mo' evs Hst)| exact (HA rsp)].
  - intros bs. apply IH; [exact (H bs)| exact (HA bs)].
Qed.

Section TdF.
Context {CE__ : Ceiling}.

(** A part of an owned block list is owned (MgT.TdInst's [own_g_app_l], word for word: this file needs no TdInst). *)
Lemma own_g_app_l : forall (L Y : list bptr) (s : GSt) mo, MOwn.own_g (L ++ Y) s mo -> MOwn.own_g L s mo.
Proof.
  intros L Y s mo H. unfold MOwn.own_g, KStep.OWN, incl in *. destruct H as [(Lv & Hc & HK & Hi) [Hnd HG]].
  split; [|split; [|exact HG]].
  - exists Lv. split; [exact Hc|]. split; [exact HK|]. intros c Hc'. apply Hi. rewrite map_app. apply in_or_app.
    left. exact Hc'.
  - rewrite map_app in Hnd. exact (List.NoDup_app_remove_r _ _ Hnd).
Qed.


Definition tdoF {A : Type} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop) : Prop :=
  forall X, mspec_fo (fun s mo => Inv s /\ GR (O ++ X) s mo) m (fun a s mo => P a s /\ GR (O' a ++ X) s mo).

Lemma tdoF_of_W : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  tdoW O Inv m O' P -> tdoF O Inv m O' P.
Proof. intros A O Inv m O' P H X. apply mspec_fo_of. exact (H X). Qed.

Lemma tdoF_ret : forall {A} (O : list bptr) (Inv : GSt -> Prop) (a : A) (P : A -> GSt -> Prop),
  (forall s, Inv s -> P a s) -> tdoF O Inv (mret a) (fun _ => O) P.
Proof. intros A O Inv a P H X. apply mspec_fo_ret. intros s mo [HI HO]. split; [exact (H s HI)| exact HO]. Qed.

Lemma tdoF_bind : forall {A B} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (k : A -> M GSt B)
    (O1 : A -> list bptr) (Q : A -> GSt -> Prop) (O2 : B -> list bptr) (P : B -> GSt -> Prop),
  tdoF O Inv m O1 Q -> (forall a, tdoF (O1 a) (Q a) (k a) O2 P) -> tdoF O Inv (mbind m k) O2 P.
Proof. intros A B O Inv m k O1 Q O2 P Hm Hk X. eapply mspec_fo_bind; [exact (Hm X)|]. intros a. exact (Hk a X). Qed.

Lemma tdoF_conseq : forall {A} (O : list bptr) (Inv Inv' : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P P' : A -> GSt -> Prop),
  (forall s, Inv' s -> Inv s) -> tdoF O Inv m O' P -> (forall a s, P a s -> P' a s) -> tdoF O Inv' m O' P'.
Proof.
  intros A O Inv Inv' m O' P P' HI Hm HP X. eapply mspec_fo_conseq; [exact (Hm X)| |].
  - intros s mo [H1 H2]. split; [exact (HI s H1)| exact H2].
  - intros a s mo [H1 H2]. split; [exact (HP a s H1)| exact H2].
Qed.

Lemma tdoF_ex : forall {A Y} (O : list bptr) (Inv : Y -> GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  (forall x, tdoF O (Inv x) m O' P) -> tdoF O (fun s => exists x, Inv x s) m O' P.
Proof. intros A Y O Inv m O' P H X s mo [[x HI] HO]. exact (H x X s mo (conj HI HO)). Qed.

Lemma tdoF_sall : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P P' : A -> GSt -> Prop),
  tdoF O Inv m O' P -> SALL Inv m P' -> tdoF O Inv m O' (fun a s => P a s /\ P' a s).
Proof.
  intros A O Inv m O' P P' Hm HS X s mo [HI HO].
  pose proof (etwf_fo_all (m s) mo _ P' (Hm X s mo (conj HI HO)) (HS s HI)) as H.
  eapply etwf_fo_mono; [exact H|]. intros [a s'] mo' [[H1 H2] H3]. cbn in *. split; [split|]; assumption.
Qed.

Lemma tdoF_frame : forall {A} (O X : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  tdoF O Inv m O' P -> tdoF (O ++ X) Inv m (fun a => O' a ++ X) P.
Proof.
  intros A O Y Inv m O' P H X. eapply mspec_fo_conseq; [exact (H (Y ++ X))| |].
  - intros s mo [HI [Ho Hw]]. split; [exact HI| split; [rewrite <- app_assoc in Ho; exact Ho| exact Hw]].
  - intros a s mo [HP [Ho Hw]]. split; [exact HP| split; [rewrite <- app_assoc; exact Ho| exact Hw]].
Qed.

Lemma tdoF_permO : forall {A} (O1 O2 : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  Permutation O1 O2 -> tdoF O1 Inv m O' P -> tdoF O2 Inv m O' P.
Proof.
  intros A O1 O2 Inv m O' P HO H X. eapply mspec_fo_conseq; [exact (H X)| |].
  - intros s mo [HI [Ho Hw]]. split; [exact HI| split; [| exact Hw]].
    eapply own_g_perm; [| exact Ho]. apply Permutation_app_tail. apply Permutation_sym. exact HO.
  - intros a s mo H'. exact H'.
Qed.

Lemma tdoF_weak : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O1 O2 : A -> list bptr)
    (P : A -> GSt -> Prop),
  (forall a s, P a s -> exists Y, Permutation (O1 a) (O2 a ++ Y)) -> tdoF O Inv m O1 P -> tdoF O Inv m O2 P.
Proof.
  intros A O Inv m O1 O2 P HW H X. eapply mspec_fo_conseq; [exact (H X)| |].
  - intros s mo HH. exact HH.
  - intros a s mo [HP [Ho Hw]]. split; [exact HP| split; [| exact Hw]].
    destruct (HW a s HP) as [Y HY]. apply (own_g_app_l _ Y). eapply own_g_perm; [| exact Ho].
    eapply Permutation_trans; [apply Permutation_app_tail; exact HY|].
    rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_comm.
Qed.

Definition TDOF : TDOI :=
  mkTDOI (fun A => tdoF (A:=A)) (fun A => tdoF_ret (A:=A)) (fun A B => tdoF_bind (A:=A) (B:=B))
         (fun A => tdoF_conseq (A:=A)) (fun A X => tdoF_ex (A:=A) (Y:=X)) (fun A => tdoF_sall (A:=A))
         (fun A => tdoF_frame (A:=A)) (fun A => tdoF_permO (A:=A)) (fun A => tdoF_weak (A:=A)).

(** Every TDOW fact is a TDOF fact. *)
Lemma TDOF_of_TDOW : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  tdoW O Inv m O' P -> tdo TDOF O Inv m O' P.
Proof. intros A O Inv m O' P H. exact (tdoF_of_W O Inv m O' P H). Qed.

(** A TDOF fact with a partial fact's post (the partial fact read at the caller's [GR]). *)
Lemma tdoF_part : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P P' : A -> GSt -> Prop),
  tdoF O Inv m O' P -> (forall X, mpart_fo (fun s mo => Inv s /\ GR (O ++ X) s mo) m (fun a s _ => P' a s)) ->
  tdoF O Inv m O' (fun a s => P a s /\ P' a s).
Proof.
  intros A O Inv m O' P P' Hm Hp X. eapply mspec_fo_conseq; [exact (mspec_fo_part _ _ _ _ (Hm X) (Hp X))| |].
  - intros s mo H. exact H.
  - intros a s mo [[H1 H2] H3]. split; [split|]; assumption.
Qed.

End TdF.
