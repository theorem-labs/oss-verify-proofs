(** * OkrExitsIn — the exit codes of a node tree, and the halting walk with the exit set {0, 2}

    [texits_in P t] says that every exit node of the tree [t] exits with a code [c] such that [P c], for every
    choice of a [Pick].  A tree with that property that is safe for [Nodes.nsafe] is safe for the stronger node
    predicate [nsafe_in P] ([tsafe_in]); the node relation stays sound under the stronger predicate
    ([node_sound_cfg_in]); the budget mark stays sound ([nrefused_sound_in]); and under [nsafe_in okr_code] every exit
    node exits with a status in [okr_codes] ([exits_ok_okr]).

    [tok P Q t] / [mok P Q m] carry the same exit fact through the specification monad [Spec.Monad.M], with a
    postcondition [Q] on the values the computation returns. *)

From Stdlib Require Import ZArith List Lia Bool.
From stdpp Require Import bitvector.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes ITreeFO MustExitTree MustExitTreeFOB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodesFO GzioNodesFOB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

(** The exit statuses {0, 2} of the halts statements, and the codes the program may pass to exit. *)
Definition okr_codes : list word := [Z_to_bv 64 0; Z_to_bv 64 2].
Definition okr_code (c : Z) : Prop := (c = 0)%Z \/ (c = 2)%Z.

Definition node_exit_in (P : Z -> Prop) (n : node) : Prop :=
  match n with NExit c => P c | _ => True end.

Fixpoint texits_in {R} (P : Z -> Prop) (t : itree node R) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => node_exit_in P n /\ forall rsp, texits_in P (k rsp)
  | Pick k => forall bs, texits_in P (k bs)
  end.

Definition nsafe_in (P : Z -> Prop) (n : node) (mo : Model) : Prop := nsafe n mo /\ node_exit_in P n.

Lemma tsafe_in : forall {R} (P : Z -> Prop) step (t : itree node R) mo,
  tsafe step nsafe t mo -> texits_in P t -> tsafe step (nsafe_in P) t mo.
Proof.
  intros R P step t. induction t as [r|n k IH|k IH]; intros mo Hs He; cbn [tsafe texits_in] in *.
  - exact I.
  - destruct Hs as [Hn Hk]. destruct He as [Hp He]. split.
    + split; [exact Hn | exact Hp].
    + intros rsp mo' evs Hst. apply IH; [exact (Hk rsp mo' evs Hst) | exact (He rsp)].
  - intros bs. apply IH; [exact (Hs bs) | exact (He bs)].
Qed.

Lemma node_sound_cfg_in : forall cfg segs (P : Z -> Prop) step,
  node_sound_cfg cfg node segs (at_node segs) step nexit minv nsafe ->
  node_sound_cfg cfg node segs (at_node segs) step nexit minv (nsafe_in P).
Proof.
  intros cfg segs P step [H1 H2 H3 H4 H5 H6]. constructor.
  - exact H1.
  - exact H2.
  - intros n ms mo evs X Ha Hh Hi Hs. exact (H3 n ms mo evs X Ha Hh Hi (proj1 Hs)).
  - intros n ms mo rsp mo' evs Ha Hh Hi Hs. exact (H4 n ms mo rsp mo' evs Ha Hh Hi (proj1 Hs)).
  - intros n ms mo code mo' Ha Hh Hi Hs. exact (H5 n ms mo code mo' Ha Hh Hi (proj1 Hs)).
  - intros n ms mo Ha Hh Hi Hs. exact (H6 n ms mo Ha Hh Hi (proj1 Hs)).
Qed.

Lemma nrefused_sound_in : forall (P : Z -> Prop) segs n ms mo, at_node segs n ms -> m_halted mo = None -> minv mo ->
  nsafe_in P n mo -> nrefused_fo n mo -> budget_refused_at segs (mkCfg ms mo).
Proof. intros P segs n ms mo Ha Hh Hi Hs Hr. exact (nodes_refused_sound segs n ms mo Ha Hh Hi (proj1 Hs) Hr). Qed.

Lemma okr_masked : forall c, okr_code c -> In (bv_and (Z_to_bv 64 c) (Z_to_bv 64 255)) okr_codes.
Proof.
  intros c [-> | ->]; unfold okr_codes; cbn [In].
  - left. first [ reflexivity | (apply bv_eq; vm_compute; reflexivity) ].
  - right. left. first [ reflexivity | (apply bv_eq; vm_compute; reflexivity) ].
Qed.

Lemma exits_ok_okr : forall segs, @exits_ok node (at_node segs) nexit minv (nsafe_in okr_code) okr_codes.
Proof.
  intros segs n ms mo code mo' _ Hh _ Hs Hex.
  destruct Hs as [_ He].
  destruct n; cbn [nexit] in Hex; try contradiction.
  cbn [node_exit_in] in He. destruct Hex as [-> ->]. split.
  - apply okr_masked. exact He.
  - apply m_killed_with_halted.
Qed.

(** The exit fact through the specification monad. *)
Section Mok.
Context {St : Type}.
Variable P : Z -> Prop.

Fixpoint tok {A} (Q : A -> Prop) (t : itree node (exc A)) : Prop :=
  match t with
  | Ret r => match r with Unr => True | Ok a => Q a end
  | Vis n k => node_exit_in P n /\ forall rsp, tok Q (k rsp)
  | Pick k => forall bs, tok Q (k bs)
  end.

Definition mok {A} (Q : A -> Prop) (m : M St A) : Prop := forall s, tok (fun p => Q (fst p)) (m s).

Lemma tok_mono : forall {A} (Q Q' : A -> Prop) t, tok Q t -> (forall a, Q a -> Q' a) -> tok Q' t.
Proof.
  intros A Q Q' t. induction t as [r|n k IH|k IH]; intros H HQ; cbn [tok] in *.
  - destruct r as [|a]; [exact I | exact (HQ a H)].
  - destruct H as [Hn Hk]. split; [exact Hn|]. intros rsp. exact (IH rsp (Hk rsp) HQ).
  - intros bs. exact (IH bs (H bs) HQ).
Qed.

Lemma tok_ebind : forall {A B} (Q1 : A -> Prop) (Q : B -> Prop) (t : itree node (exc A))
    (f : A -> itree node (exc B)),
  tok Q1 t -> (forall a, Q1 a -> tok Q (f a)) -> tok Q (ebind t f).
Proof.
  intros A B Q1 Q t f. unfold ebind. induction t as [r|n k IH|k IH]; intros H Hf; cbn [ITree.bind tok] in *.
  - destruct r as [|a]; cbn [tok]; [exact I | exact (Hf a H)].
  - destruct H as [Hn Hk]. split; [exact Hn|]. intros rsp. exact (IH rsp (Hk rsp) Hf).
  - intros bs. exact (IH bs (H bs) Hf).
Qed.

Lemma mok_mono : forall {A} (Q Q' : A -> Prop) (m : M St A), mok Q m -> (forall a, Q a -> Q' a) -> mok Q' m.
Proof. intros A Q Q' m H HQ s. apply (tok_mono _ _ _ (H s)). intros p. apply HQ. Qed.

Lemma mok_mono_t : forall {A} (Q : A -> Prop) (m : M St A), mok (fun _ => True) m -> (forall a, Q a) -> mok Q m.
Proof. intros A Q m H HQ. apply (mok_mono _ _ _ H). intros a _. apply HQ. Qed.

Lemma mok_ret : forall {A} (Q : A -> Prop) (a : A), Q a -> mok Q (mret a).
Proof. intros A Q a H s. exact H. Qed.

Lemma mok_unr : forall {A} (Q : A -> Prop), mok Q (@munr St A).
Proof. intros A Q s. exact I. Qed.

Lemma mok_get : forall (Q : St -> Prop), (forall s, Q s) -> mok Q mget.
Proof. intros Q H s. exact (H s). Qed.

Lemma mok_upd : forall (Q : unit -> Prop) f, Q tt -> mok Q (mupd f).
Proof. intros Q f H s. exact H. Qed.

Lemma mok_put : forall (Q : unit -> Prop) s', Q tt -> mok Q (mput s').
Proof. intros Q s' H s. exact H. Qed.

Lemma mok_pick : forall (Q : list Z -> Prop) n, (forall bs, Q bs) -> mok Q (mpick n).
Proof. intros Q n H s. cbn [mpick tok]. intros bs. exact (H _). Qed.

Lemma mok_sys : forall {A} (Q : A -> Prop) n (dec : resp -> option A),
  node_exit_in P n -> (forall rsp a, dec rsp = Some a -> Q a) -> mok Q (msys n dec).
Proof.
  intros A Q n dec Hn Hd s. unfold msys, enode. cbn [tok]. split; [exact Hn|].
  intros rsp. destruct (dec rsp) as [a|] eqn:E; cbn [tok fst]; [exact (Hd rsp a E) | exact I].
Qed.

Lemma mok_bind : forall {A B} (Q1 : A -> Prop) (Q : B -> Prop) (m : M St A) (f : A -> M St B),
  mok Q1 m -> (forall a, Q1 a -> mok Q (f a)) -> mok Q (mbind m f).
Proof.
  intros A B Q1 Q m f Hm Hf s. unfold mbind. cbv beta.
  apply (tok_ebind (fun p => Q1 (fst p))); [exact (Hm s)|].
  intros [a s'] Ha. exact (Hf a Ha s').
Qed.

Lemma mok_bind_t : forall {A B} (Q : B -> Prop) (m : M St A) (f : A -> M St B),
  mok (fun _ => True) m -> (forall a, mok Q (f a)) -> mok Q (mbind m f).
Proof. intros A B Q m f Hm Hf. apply (mok_bind (fun _ => True)); [exact Hm|]. intros a _. exact (Hf a). Qed.

Lemma mok_bind_ret : forall {A B} (Q : B -> Prop) (a : A) (f : A -> M St B), mok Q (f a) -> mok Q (mbind (mret a) f).
Proof.
  intros A B Q a f H. apply (mok_bind (fun x => x = a)); [apply mok_ret; reflexivity | intros x ->; exact H].
Qed.

Lemma mok_loop : forall {X R} (Q : R -> Prop) fuel (body : X -> M St (X + R)) x,
  (forall x, mok (fun r => match r with inl _ => True | inr v => Q v end) (body x)) ->
  mok Q (mloop fuel body x).
Proof.
  intros X R Q fuel body. induction fuel as [|f IH]; intros x Hb; cbn [mloop].
  - apply mok_unr.
  - apply (mok_bind (fun r => match r with inl _ => True | inr v => Q v end)); [exact (Hb x)|].
    intros [x'|v] Hv.
    + exact (IH x' Hb).
    + exact (mok_ret Q v Hv).
Qed.

End Mok.

(** A tree whose computation has the exit fact. *)
Lemma texits_ebind : forall {A B} (P : Z -> Prop) (Q : A -> Prop) (t : itree node (exc A))
    (f : A -> itree node (exc B)),
  tok P Q t -> (forall a, Q a -> texits_in P (f a)) -> texits_in P (ebind t f).
Proof.
  intros A B P Q t f. unfold ebind. induction t as [r|n k IH|k IH]; intros H Hf; cbn [ITree.bind tok texits_in] in *.
  - destruct r as [|a]; cbn [texits_in]; [exact I | exact (Hf a H)].
  - destruct H as [Hn Hk]. split; [exact Hn|]. intros rsp. exact (IH rsp (Hk rsp) Hf).
  - intros bs. exact (IH bs (H bs) Hf).
Qed.

(** Automation: one step of a [mok] goal whose postcondition is [True] at every intermediate bind. *)
Ltac mok_true :=
  intros; cbn beta iota;
  repeat match goal with
         | |- context [match ?x with _ => _ end] => is_var x; destruct x; cbn beta iota
         end;
  exact I.

(** GzH/GzioNodes' open node is never an exit node. *)
Lemma nexit_open_node : forall (P : Z -> Prop) b f, node_exit_in P (GzioNodes.open_node b f).
Proof. intros P b f. unfold node_exit_in, GzioNodes.open_node. destruct (Z.eqb _ _); exact I. Qed.

(** A node that is not an exit node, possibly chosen by an [if] or [match] on a variable. *)
Ltac mok_nexit :=
  first [ exact I
        | apply nexit_open_node
        | (cbv [node_exit_in]; hnf; exact I)
        | (cbv [node_exit_in]; hnf;
           repeat match goal with |- context [match ?x with _ => _ end] => is_var x; destruct x end;
           repeat match goal with |- context [if ?b then _ else _] => destruct b end;
           hnf; exact I) ].

Ltac mok_leaf :=
  cbv beta;
  first [ exact I
        | reflexivity
        | assumption
        | (left; reflexivity)
        | (right; reflexivity)
        | (left; vm_compute; reflexivity)
        | (right; vm_compute; reflexivity)
        | mok_true ].

Ltac mok_step :=
  first [
    lazymatch goal with
    | |- mok _ _ ((fun _ => _) _) => cbv beta
    | |- mok _ _ (mbind (mret _) _) => apply mok_bind_ret; cbv beta
    | |- mok _ _ (mbind _ _) => apply mok_bind_t; [ | intros ?; cbv beta ]
    | |- mok _ _ (mret _) => apply mok_ret; mok_leaf
    | |- mok _ _ munr => apply mok_unr
    | |- mok _ _ mget => apply mok_get; mok_true
    | |- mok _ _ (mupd _) => apply mok_upd; mok_leaf
    | |- mok _ _ (mput _) => apply mok_put; mok_leaf
    | |- mok _ _ (mpick _) => apply mok_pick; mok_true
    | |- mok _ _ (msys _ _) => apply mok_sys; [ mok_nexit | mok_true ]
    | |- mok _ _ (mloop _ _ _) => apply mok_loop; intros ?
    | |- mok _ _ (match ?x with _ => _ end) => first [ progress (cbn beta iota) | destruct x ]
    end
  | progress (cbv zeta) ].
