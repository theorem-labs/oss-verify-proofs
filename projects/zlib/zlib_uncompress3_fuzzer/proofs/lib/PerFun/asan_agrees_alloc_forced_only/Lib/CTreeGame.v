(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 57 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/ITree.v, SHA-256
   cd33a0b2a4bb3628d7d038b3eb0d137a9e62828a6f6c6c7f20c1ff5f3992e25d; a tree with choices as a game; call and angel have
   the form of tsafe and ttrace; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/CTreeGame.v, SHA-256
   bc2a781f4a9413d7fc4ff9ea6ad3af9f6e0c01e50ee40edc049219226e3c1df1; with the module paths of this target. *)
(** * Lib/CTreeGame: traces of a choice tree with its choices left open

    A choice tree ([Lib/CTree.ctree]) has nodes that the kernel answers ([CVis]) and nodes where the program may go
    either way ([CChoice]).  [CTree.res D] closes the choices with a function [D] of the answers so far.  This file
    reads the tree without such a function, so no lemma here needs an axiom of choice:
    - [call PN PR c mo]: along every answer and every branch, each node meets [PN] and each leaf meets [PR];
    - [angel c mo tr K]: some answers and SOME branch at each choice give the events [tr], then [K];
    - [demon c mo tr K]: EVERY branch at each choice has answers that give the events [tr], then [K].
    A run of the machine has only traces that [angel] has, and it has every trace that [demon] has
    ([ck/CTreeRun.v]).  Where a model's proof gives [angel -> demon], the two are the traces of [res D] for every [D].
      *)
From Stdlib Require Import List Bool PeanoNat.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  CTree.
Import ListNotations.

Definition stepT (node : Type) : Type := node -> Model -> resp -> Model -> list event -> Prop.
Definition exitT (node : Type) : Type := node -> Model -> word -> Model -> Prop.

(** ** A fact at every node and leaf *)

Fixpoint call {node R : Type} (step : stepT node) (PN : node -> Model -> Prop) (PR : R -> Model -> Prop)
    (c : ctree node R) (mo : Model) : Prop :=
  match c with
  | CRet r => PR r mo
  | CVis n k => PN n mo /\ forall rsp mo' evs, step n mo rsp mo' evs -> call step PN PR (k rsp) mo'
  | CChoice a b => call step PN PR a mo /\ call step PN PR b mo
  end.

Fixpoint tall {node R : Type} (step : stepT node) (PN : node -> Model -> Prop) (PR : R -> Model -> Prop)
    (t : itree node R) (mo : Model) : Prop :=
  match t with
  | Ret r => PR r mo
  | Vis n k => PN n mo /\ forall rsp mo' evs, step n mo rsp mo' evs -> tall step PN PR (k rsp) mo'
  end.

Lemma call_mono : forall {node R} step (PN PN' : node -> Model -> Prop) (PR PR' : R -> Model -> Prop) c mo,
  call step PN PR c mo ->
  (forall n mo', PN n mo' -> PN' n mo') -> (forall r mo', PR r mo' -> PR' r mo') -> call step PN' PR' c mo.
Proof.
  intros node R step PN PN' PR PR' c. induction c as [r | n k IH | a IHa b IHb]; intros mo H HN HR; cbn in *.
  - exact (HR _ _ H).
  - destruct H as [Hn Hk]. split; [exact (HN _ _ Hn) |]. intros rsp mo' evs Hst. exact (IH rsp mo' (Hk _ _ _ Hst) HN
    HR).
  - destruct H as [Ha Hb]. split; [exact (IHa mo Ha HN HR) | exact (IHb mo Hb HN HR)].
Qed.

Lemma call_cbind : forall {node A B} step (PN : node -> Model -> Prop) (PR : B -> Model -> Prop)
    (c : ctree node A) (f : A -> ctree node B) mo,
  call step PN PR (cbind c f) mo <-> call step PN (fun r mo' => call step PN PR (f r) mo') c mo.
Proof.
  intros node A B step PN PR c f. induction c as [r | n k IH | a IHa b IHb]; intros mo; cbn.
  - tauto.
  - split; intros [Hn Hk]; (split; [exact Hn |]); intros rsp mo' evs Hst;
      [exact (proj1 (IH rsp mo') (Hk _ _ _ Hst)) | exact (proj2 (IH rsp mo') (Hk _ _ _ Hst))].
  - rewrite (IHa mo), (IHb mo). tauto.
Qed.

(** [D] with the answer [v] at histories as long as [h]: what a resolution needs to take a given branch at [h]. *)
Definition at_len (h : hist) (v : bool) (D : hist -> bool) : hist -> bool :=
  fun h2 => if Nat.eqb (length h2) (length h) then v else D h2.

Lemma at_len_here : forall h v D, at_len h v D h = v.
Proof. intros h v D. unfold at_len. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma at_len_later : forall h v D e h', at_len h v D ((h ++ [e]) ++ h') = D ((h ++ [e]) ++ h').
Proof.
  intros h v D e h'. unfold at_len. destruct (Nat.eqb_spec (length ((h ++ [e]) ++ h')) (length h)) as [E | _]; [|
    reflexivity].
  exfalso. rewrite !length_app in E. cbn in E. rewrite <- Nat.add_assoc in E.
  rewrite <- (Nat.add_0_r (length h)) in E at 2. apply Nat.add_cancel_l in E. discriminate E.
Qed.

(** A fact of every resolution's nodes and leaves is a fact of the tree's. *)
Lemma call_of_res : forall {node R} step (PN : node -> Model -> Prop) (PR : R -> Model -> Prop) (c : ctree node R) h mo,
  (forall D, tall step PN PR (res D h c) mo) -> call step PN PR c mo.
Proof.
  intros node R step PN PR c. induction c as [r | n k IH | a IHa b IHb]; intros h mo H.
  - exact (H (fun _ => true)).
  - cbn. split; [exact (proj1 (H (fun _ => true))) |]. intros rsp mo' evs Hst.
    apply (IH rsp (h ++ [HR rsp])). intros D. exact (proj2 (H D) rsp mo' evs Hst).
  - cbn. split.
    + apply (IHa (h ++ [HD true])). intros D. pose proof (H (at_len h true D)) as HD'. cbn in HD'.
      rewrite at_len_here in HD'.
      rewrite <- (res_local node a (at_len h true D) D (h ++ [HD true]) (at_len_later h true D (HD true))). exact HD'.
    + apply (IHb (h ++ [HD false])). intros D. pose proof (H (at_len h false D)) as HD'. cbn in HD'.
      rewrite at_len_here in HD'.
      rewrite <- (res_local node b (at_len h false D) D (h ++ [HD false]) (at_len_later h false D (HD false))). exact
        HD'.
Qed.

Lemma tall_and : forall {node R} step (PN PN' : node -> Model -> Prop) (PR PR' : R -> Model -> Prop) t mo,
  tall step PN PR t mo -> tall step PN' PR' t mo ->
  tall step (fun n mo' => PN n mo' /\ PN' n mo') (fun r mo' => PR r mo' /\ PR' r mo') t mo.
Proof.
  intros node R step PN PN' PR PR' t. induction t as [r | n k IH]; intros mo H H'; cbn in *.
  - split; assumption.
  - destruct H as [Hn Hk]. destruct H' as [Hn' Hk']. split; [split; assumption |].
    intros rsp mo' evs Hst. exact (IH rsp mo' (Hk _ _ _ Hst) (Hk' _ _ _ Hst)).
Qed.

(** The tree facts of [Lib/ITree] in this form. *)
Lemma tall_leaves : forall {node R} (step : stepT node) (t : itree node R) mo,
  leaves_unreachable_m step t mo -> tall step (fun _ _ => True) (fun _ _ => False) t mo.
Proof.
  intros node R step t. induction t as [r | n k IH]; intros mo H.
  - exact (leaves_unreachable_m_ret node step r mo H).
  - cbn. split; [exact I |]. intros rsp mo' evs Hst. apply IH. exact (leaves_unreachable_m_step node step n k mo rsp mo'
    evs H Hst).
Qed.

Lemma tall_tsafe : forall {node R} (step : stepT node) nsafe (t : itree node R) mo,
  tsafe step nsafe t mo -> tall step nsafe (fun _ _ => True) t mo.
Proof.
  intros node R step nsafe t. induction t as [r | n k IH]; intros mo H; [exact I |].
  destruct H as [Hn Hk]. split; [exact Hn |]. intros rsp mo' evs Hst. exact (IH rsp mo' (Hk _ _ _ Hst)).
Qed.

(** ** Traces with the choices open *)

Fixpoint angel {node R : Type} (step : stepT node) (exit_ : exitT node) (c : ctree node R) (mo : Model)
    (tr : list event) (K : R -> Model -> list event -> Prop) : Prop :=
  match c with
  | CRet r => K r mo tr
  | CVis n k => (exists code mo', exit_ n mo code mo' /\ tr = [ExitEv code (m_fs mo')])
             \/ (exists rsp mo' evs tr', step n mo rsp mo' evs /\ angel step exit_ (k rsp) mo' tr' K /\ tr = evs ++ tr')
  | CChoice a b => angel step exit_ a mo tr K \/ angel step exit_ b mo tr K
  end.

Fixpoint demon {node R : Type} (step : stepT node) (exit_ : exitT node) (c : ctree node R) (mo : Model)
    (tr : list event) (K : R -> Model -> list event -> Prop) : Prop :=
  match c with
  | CRet r => K r mo tr
  | CVis n k => (exists code mo', exit_ n mo code mo' /\ tr = [ExitEv code (m_fs mo')])
             \/ (exists rsp mo' evs tr', step n mo rsp mo' evs /\ demon step exit_ (k rsp) mo' tr' K /\ tr = evs ++ tr')
  | CChoice a b => demon step exit_ a mo tr K /\ demon step exit_ b mo tr K
  end.

(** The end of a full trace. *)
Definition Kend {R : Type} : R -> Model -> list event -> Prop := fun _ _ tr => tr = [].

Lemma angel_mono : forall {node R} step exit_ (c : ctree node R) mo tr (K K' : R -> Model -> list event -> Prop),
  angel step exit_ c mo tr K -> (forall r mo' tr', K r mo' tr' -> K' r mo' tr') -> angel step exit_ c mo tr K'.
Proof.
  intros node R step exit_ c. induction c as [r | n k IH | a IHa b IHb]; intros mo tr K K' H HK; cbn in *.
  - exact (HK _ _ _ H).
  - destruct H as [H | (rsp & mo' & evs & tr' & Hst & H & E)]; [left; exact H |].
    right. exists rsp, mo', evs, tr'. split; [exact Hst |]. split; [exact (IH rsp _ _ _ _ H HK) | exact E].
  - destruct H as [H | H]; [left; exact (IHa _ _ _ _ H HK) | right; exact (IHb _ _ _ _ H HK)].
Qed.

Lemma demon_mono : forall {node R} step exit_ (c : ctree node R) mo tr (K K' : R -> Model -> list event -> Prop),
  demon step exit_ c mo tr K -> (forall r mo' tr', K r mo' tr' -> K' r mo' tr') -> demon step exit_ c mo tr K'.
Proof.
  intros node R step exit_ c. induction c as [r | n k IH | a IHa b IHb]; intros mo tr K K' H HK; cbn in *.
  - exact (HK _ _ _ H).
  - destruct H as [H | (rsp & mo' & evs & tr' & Hst & H & E)]; [left; exact H |].
    right. exists rsp, mo', evs, tr'. split; [exact Hst |]. split; [exact (IH rsp _ _ _ _ H HK) | exact E].
  - destruct H as [Ha Hb]. split; [exact (IHa _ _ _ _ Ha HK) | exact (IHb _ _ _ _ Hb HK)].
Qed.

Lemma demon_angel : forall {node R} step exit_ (c : ctree node R) mo tr (K : R -> Model -> list event -> Prop),
  demon step exit_ c mo tr K -> angel step exit_ c mo tr K.
Proof.
  intros node R step exit_ c. induction c as [r | n k IH | a IHa b IHb]; intros mo tr K H; cbn in *.
  - exact H.
  - destruct H as [H | (rsp & mo' & evs & tr' & Hst & H & E)]; [left; exact H |].
    right. exists rsp, mo', evs, tr'. split; [exact Hst |]. split; [exact (IH rsp _ _ _ H) | exact E].
  - left. exact (IHa _ _ _ (proj1 H)).
Qed.

(** The facts of the leaves can be used at the end of a trace. *)
Lemma angel_all : forall {node R} step exit_ PN (PR : R -> Model -> Prop) (c : ctree node R) mo tr K,
  call step PN PR c mo -> angel step exit_ c mo tr K ->
  angel step exit_ c mo tr (fun r mo' tr' => PR r mo' /\ K r mo' tr').
Proof.
  intros node R step exit_ PN PR c. induction c as [r | n k IH | a IHa b IHb]; intros mo tr K HC H; cbn in *.
  - split; assumption.
  - destruct H as [H | (rsp & mo' & evs & tr' & Hst & H & E)]; [left; exact H |].
    right. exists rsp, mo', evs, tr'. split; [exact Hst |].
    split; [exact (IH rsp _ _ _ (proj2 HC _ _ _ Hst) H) | exact E].
  - destruct HC as [HCa HCb]. destruct H as [H | H]; [left; exact (IHa _ _ _ HCa H) | right; exact (IHb _ _ _ HCb H)].
Qed.

Lemma demon_all : forall {node R} step exit_ PN (PR : R -> Model -> Prop) (c : ctree node R) mo tr K,
  call step PN PR c mo -> demon step exit_ c mo tr (fun r mo' tr' => PR r mo' -> K r mo' tr') ->
  demon step exit_ c mo tr K.
Proof.
  intros node R step exit_ PN PR c. induction c as [r | n k IH | a IHa b IHb]; intros mo tr K HC H; cbn in *.
  - exact (H HC).
  - destruct H as [H | (rsp & mo' & evs & tr' & Hst & H & E)]; [left; exact H |].
    right. exists rsp, mo', evs, tr'. split; [exact Hst |].
    split; [exact (IH rsp _ _ _ (proj2 HC _ _ _ Hst) H) | exact E].
  - destruct HC as [HCa HCb]. destruct H as [Ha Hb]. split; [exact (IHa _ _ _ HCa Ha) | exact (IHb _ _ _ HCb Hb)].
Qed.

Lemma angel_cbind : forall {node A B} step exit_ (c : ctree node A) (f : A -> ctree node B) mo tr K,
  angel step exit_ (cbind c f) mo tr K <-> angel step exit_ c mo tr (fun r mo' tr' => angel step exit_ (f r) mo' tr' K).
Proof.
  intros node A B step exit_ c f. induction c as [r | n k IH | a IHa b IHb]; intros mo tr K; cbn.
  - tauto.
  - split; (intros [H | (rsp & mo' & evs & tr' & Hst & H & E)]; [left; exact H |]);
      right; exists rsp, mo', evs, tr'; (split; [exact Hst |]); (split; [apply (IH rsp); exact H | exact E]).
  - rewrite (IHa mo tr K), (IHb mo tr K). tauto.
Qed.

Lemma demon_cbind : forall {node A B} step exit_ (c : ctree node A) (f : A -> ctree node B) mo tr K,
  demon step exit_ (cbind c f) mo tr K <-> demon step exit_ c mo tr (fun r mo' tr' => demon step exit_ (f r) mo' tr' K).
Proof.
  intros node A B step exit_ c f. induction c as [r | n k IH | a IHa b IHb]; intros mo tr K; cbn.
  - tauto.
  - split; (intros [H | (rsp & mo' & evs & tr' & Hst & H & E)]; [left; exact H |]);
      right; exists rsp, mo', evs, tr'; (split; [exact Hst |]); (split; [apply (IH rsp); exact H | exact E]).
  - rewrite (IHa mo tr K), (IHb mo tr K). tauto.
Qed.

(** ** A tree without choices *)

Lemma call_cinj : forall {node R} step (PN : node -> Model -> Prop) (PR : R -> Model -> Prop) (t : itree node R) mo,
  call step PN PR (cinj t) mo <-> tall step PN PR t mo.
Proof.
  intros node R step PN PR t. induction t as [r | n k IH]; intros mo; cbn; [tauto |].
  split; intros [Hn Hk]; (split; [exact Hn |]); intros rsp mo' evs Hst; apply (IH rsp mo'); exact (Hk _ _ _ Hst).
Qed.

(** A trace of a tree: it ends in an exit, or it reaches a leaf and [K] has the rest. *)
Definition tends {node R : Type} (step : stepT node) (exit_ : exitT node) (t : itree node R) (mo : Model)
    (tr : list event) (K : R -> Model -> list event -> Prop) : Prop :=
  texit step exit_ t mo tr \/ exists tr1 r mo' tr2, tpath step t mo tr1 r mo' /\ K r mo' tr2 /\ tr = tr1 ++ tr2.

Lemma tends_ret : forall {node R} step exit_ (r : R) mo tr K,
  tends (node := node) step exit_ (Ret r) mo tr K <-> K r mo tr.
Proof.
  intros node R step exit_ r mo tr K. unfold tends. cbn. split.
  - intros [[] | (tr1 & r0 & mo' & tr2 & (<- & -> & ->) & H & ->)]. exact H.
  - intros H. right. exists [], r, mo, tr. repeat split; auto.
Qed.

Lemma tends_vis : forall {node R} step exit_ n (k : resp -> itree node R) mo tr K,
  tends step exit_ (Vis n k) mo tr K <->
  (exists code mo', exit_ n mo code mo' /\ tr = [ExitEv code (m_fs mo')])
  \/ (exists rsp mo' evs tr', step n mo rsp mo' evs /\ tends step exit_ (k rsp) mo' tr' K /\ tr = evs ++ tr').
Proof.
  intros node R step exit_ n k mo tr K. unfold tends. cbn. split.
  - intros [[H | (rsp & mo' & evs & tr' & Hst & H & E)]
           | (tr1 & r & mo2 & tr2 & (rsp & mo' & evs & tr' & Hst & H & ->) & HK & ->)].
    + left. exact H.
    + right. exists rsp, mo', evs, tr'. split; [exact Hst |]. split; [left; exact H | exact E].
    + right. exists rsp, mo', evs, (tr' ++ tr2). split; [exact Hst |].
      split; [right; exists tr', r, mo2, tr2; auto | symmetry; apply app_assoc].
  - intros [H | (rsp & mo' & evs & tr' & Hst & [H | (tr1 & r & mo2 & tr2 & H & HK & ->)] & ->)].
    + left. left. exact H.
    + left. right. exists rsp, mo', evs, tr'. auto.
    + right. exists (evs ++ tr1), r, mo2, tr2. split; [exists rsp, mo', evs, tr1; auto |].
      split; [exact HK | apply app_assoc].
Qed.

Lemma angel_cinj : forall {node R} step exit_ (t : itree node R) mo tr K,
  angel step exit_ (cinj t) mo tr K <-> tends step exit_ t mo tr K.
Proof.
  intros node R step exit_ t. induction t as [r | n k IH]; intros mo tr K; cbn [cinj].
  - rewrite tends_ret. cbn. tauto.
  - rewrite tends_vis. cbn. split; (intros [H | (rsp & mo' & evs & tr' & Hst & H & E)]; [left; exact H |]);
      right; exists rsp, mo', evs, tr'; (split; [exact Hst |]); (split; [apply (IH rsp); exact H | exact E]).
Qed.

Lemma demon_cinj : forall {node R} step exit_ (t : itree node R) mo tr K,
  demon step exit_ (cinj t) mo tr K <-> tends step exit_ t mo tr K.
Proof.
  intros node R step exit_ t. induction t as [r | n k IH]; intros mo tr K; cbn [cinj].
  - rewrite tends_ret. cbn. tauto.
  - rewrite tends_vis. cbn. split; (intros [H | (rsp & mo' & evs & tr' & Hst & H & E)]; [left; exact H |]);
      right; exists rsp, mo', evs, tr'; (split; [exact Hst |]); (split; [apply (IH rsp); exact H | exact E]).
Qed.

(** A trace of [tends] with [Kend] is a trace of [Lib/ITree.ttrace]. *)
Lemma tends_ttrace : forall {node R} step exit_ (t : itree node R) mo tr,
  tends step exit_ t mo tr Kend <-> ttrace step exit_ t mo tr.
Proof.
  intros node R step exit_ t mo tr. rewrite ttrace_split. unfold tends, Kend. split.
  - intros [H | (tr1 & r & mo' & tr2 & H & -> & ->)]; [left; exact H |]. right. exists r, mo'. rewrite app_nil_r. exact
    H.
  - intros [H | (r & mo' & H)]; [left; exact H |]. right. exists tr, r, mo', []. rewrite app_nil_r. auto.
Qed.

(** ** The resolutions of a choice tree lie between the two *)

Lemma demon_res : forall {node R} step exit_ (c : ctree node R) D h mo tr K,
  demon step exit_ c mo tr K -> tends step exit_ (res D h c) mo tr K.
Proof.
  intros node R step exit_ c. induction c as [r | n k IH | a IHa b IHb]; intros D h mo tr K H; cbn [res].
  - apply tends_ret. exact H.
  - apply tends_vis. cbn in H. destruct H as [H | (rsp & mo' & evs & tr' & Hst & H & E)]; [left; exact H |].
    right. exists rsp, mo', evs, tr'. split; [exact Hst |]. split; [exact (IH rsp D _ _ _ _ H) | exact E].
  - destruct (D h); [exact (IHa D _ _ _ _ (proj1 H)) | exact (IHb D _ _ _ _ (proj2 H))].
Qed.

Lemma res_angel : forall {node R} step exit_ (c : ctree node R) D h mo tr K,
  tends step exit_ (res D h c) mo tr K -> angel step exit_ c mo tr K.
Proof.
  intros node R step exit_ c. induction c as [r | n k IH | a IHa b IHb]; intros D h mo tr K H; cbn [res] in H.
  - apply tends_ret in H. exact H.
  - apply tends_vis in H. cbn. destruct H as [H | (rsp & mo' & evs & tr' & Hst & H & E)]; [left; exact H |].
    right. exists rsp, mo', evs, tr'. split; [exact Hst |]. split; [exact (IH rsp D _ _ _ _ H) | exact E].
  - cbn. destruct (D h); [left; exact (IHa D _ _ _ _ H) | right; exact (IHb D _ _ _ _ H)].
Qed.
